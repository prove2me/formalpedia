-- Prove2me | solution 1 for CityLWE.recovery_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T23:11:28.086143+00:00
-- url     : https://prove2.me/submissions/bf6320a9-74d4-4568-bd21-1cab668ee284

import Mathlib
import Definitions.hex_4f.hex_e8.Def_CityLWE_RecoveryTest

-- ===== Work/Basic =====
section S_Work_Basic

set_option autoImplicit false
open Finset QAlgorithms.Complexity PPSLattice

namespace CityLWE.Agree

/-! ### PMFs on finite types as real sums -/

lemma toReal_bind {α β : Type} [Fintype α] (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a, (p a).toReal * ((f a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top _ b)

lemma toReal_map {α β : Type} [Fintype α] [DecidableEq β] (p : PMF α) (g : α → β) (b : β) :
    ((p.map g) b).toReal = ∑ a, (p a).toReal * (if g a = b then 1 else 0) := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : g a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top p a
    · simp

lemma pmf_sum_toReal {α : Type} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h]
  simp

/-! ### Weights of the sampling laws -/

lemma iidVec_apply {α : Type} (p : PMF α) : ∀ (k : ℕ) (v : Fin k → α),
    iidVec p k v = ∏ i, p (v i)
  | 0, v => by
      simp only [iidVec, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
      rw [if_pos (funext fun i => Fin.elim0 i)]
  | k + 1, v => by
      classical
      rw [iidVec, PMF.bind_apply, Fin.prod_univ_succ]
      rw [tsum_eq_single (v 0)]
      · congr 1
        rw [PMF.map_apply, tsum_eq_single (Fin.tail v)]
        · rw [if_pos (Fin.cons_self_tail v).symm, iidVec_apply p k]; rfl
        · intro w hw
          rw [if_neg]
          intro h
          apply hw
          rw [h]; rfl
      · intro a ha
        rw [PMF.map_apply]
        refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun w => ?_)
        rw [if_neg]
        intro h; apply ha; rw [h]; rfl

lemma uniformZq_apply (q : ℕ) [NeZero q] (x : ZMod q) : uniformZq q x = (q : ENNReal)⁻¹ := by
  have hne : (Finset.range q).Nonempty := ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne q)]⟩
  rw [uniformZq, MinSumClust.unifOr, dif_pos hne, PMF.map_apply, tsum_eq_single x.val]
  · rw [if_pos (ZMod.natCast_zmod_val x).symm, PMF.uniformOfFinset_apply, if_pos]
    · simp
    · simpa using ZMod.val_lt x
  · intro v hv
    by_cases hxv : x = (v : ZMod q)
    · have hm : v ∉ Finset.range q := by
        intro hm; apply hv
        rw [hxv, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hm)]
      simp [hxv, PMF.uniformOfFinset_apply, hm]
    · simp [hxv]

lemma uniformZq_toReal (q : ℕ) [NeZero q] (x : ZMod q) :
    (uniformZq q x).toReal = (q : ℝ)⁻¹ := by
  rw [uniformZq_apply]; simp

lemma iidVec_uniform_toReal (q : ℕ) [NeZero q] (k : ℕ) (v : Fin k → ZMod q) :
    (iidVec (uniformZq q) k v).toReal = (q : ℝ)⁻¹ ^ k := by
  rw [iidVec_apply, ENNReal.toReal_prod]
  simp [uniformZq_toReal]

lemma uniformMat_toReal (q : ℕ) [NeZero q] (a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    (uniformMat q a b A).toReal = (q : ℝ)⁻¹ ^ (a * b) := by
  have hA : uniformMat q a b A = iidVec (iidVec (uniformZq q) b) a (fun i => A i) := by
    classical
    rw [uniformMat, PMF.map_apply, tsum_eq_single (fun i => A i)]
    · exact if_pos rfl
    · intro w hw
      rw [if_neg]
      intro h; apply hw; funext i; rw [h]; rfl
  rw [hA, iidVec_apply, ENNReal.toReal_prod]
  simp only [iidVec_uniform_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

lemma iidVec_toReal {α : Type} (p : PMF α) (k : ℕ) (v : Fin k → α) :
    (iidVec p k v).toReal = ∏ i, (p (v i)).toReal := by
  rw [iidVec_apply, ENNReal.toReal_prod]

lemma coinLaw_map_toReal (K : ℕ) (g : List Bool → Bool) :
    (((coinLaw K).map g) true).toReal =
      ∑ c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ * (if g (List.ofFn c) then 1 else 0) := by
  rw [coinLaw, PMF.map_comp, toReal_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PMF.uniformOfFintype_apply]
  by_cases h : g (List.ofFn c) <;> simp [h]

end CityLWE.Agree

end S_Work_Basic

-- ===== Work/Mask =====
section S_Work_Mask

set_option autoImplicit false
open Finset QAlgorithms.Complexity PPSLattice

namespace CityLWE.Agree

lemma bitsVal_cons (b : Bool) (l : List Bool) : bitsVal (b :: l) = b.toNat + 2 * bitsVal l := rfl

lemma bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
      rw [bitsVal_cons, List.length_cons, pow_succ]
      have : b.toNat ≤ 1 := Bool.toNat_le b
      omega

lemma bitsVal_inj : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
    bitsVal l₁ = bitsVal l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hl, hv => by
      rw [bitsVal_cons, bitsVal_cons] at hv
      have hl' : l.length = l'.length := by simpa using hl
      have hb : b = b' ∧ bitsVal l = bitsVal l' := by
        cases b <;> cases b' <;> simp at hv ⊢ <;> omega
      rw [hb.1, bitsVal_inj l l' hl' hb.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Equal base-`q` digits `0, …, n-1` give equal residues modulo `q ^ n`. -/
lemma mod_pow_of_digits (q : ℕ) : ∀ (n v₁ v₂ : ℕ),
    (∀ i : Fin n, ((v₁ / q ^ (i : ℕ) : ℕ) : ZMod q) = ((v₂ / q ^ (i : ℕ) : ℕ) : ZMod q)) →
    v₁ % q ^ n = v₂ % q ^ n
  | 0, v₁, v₂, _ => by simp [Nat.mod_one]
  | n + 1, v₁, v₂, h => by
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
      have ih := mod_pow_of_digits q n v₁ v₂ fun i => h (Fin.castSucc i)
      have hn := h (Fin.last n)
      simp only [Fin.val_last] at hn
      rw [ZMod.natCast_eq_natCast_iff'] at hn
      rw [ih, hn]

lemma mask_count (q n L : ℕ) (hq : 0 < q) (x : Fin n → ZMod q) :
    (univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card ≤
      2 ^ L / q ^ n + 1 := by
  have hN : 0 < q ^ n := pow_pos hq n
  calc (univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card
      ≤ (Finset.range (2 ^ L / q ^ n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun R => bitsVal (List.ofFn R) / q ^ n) ?_ ?_
        · intro R _
          simp only [Finset.coe_range, Set.mem_Iio]
          have hlt := bitsVal_lt (List.ofFn R)
          rw [List.length_ofFn] at hlt
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
        · intro R₁ h₁ R₂ h₂ hdiv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
          have hmod : bitsVal (List.ofFn R₁) % q ^ n = bitsVal (List.ofFn R₂) % q ^ n := by
            refine mod_pow_of_digits q n _ _ fun i => ?_
            have e₁ := congrFun h₁ i
            have e₂ := congrFun h₂ i
            simp only [maskOf] at e₁ e₂
            rw [e₁, e₂]
          have hv : bitsVal (List.ofFn R₁) = bitsVal (List.ofFn R₂) := by
            simp only at hdiv
            rw [← Nat.div_add_mod (bitsVal (List.ofFn R₁)) (q ^ n),
              ← Nat.div_add_mod (bitsVal (List.ofFn R₂)) (q ^ n), hdiv, hmod]
          exact List.ofFn_injective (bitsVal_inj _ _ (by simp) hv)
    _ = 2 ^ L / q ^ n + 1 := Finset.card_range _

/-- The mask has point masses at most `1/q^n + 2^{-L}`. -/
lemma mask_mass (q n L : ℕ) (hq : 0 < q) (x : Fin n → ZMod q) :
    ∑ R : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ * (if maskOf q n (List.ofFn R) = x then 1 else 0) ≤
      1 / (q : ℝ) ^ n + 1 / (2 : ℝ) ^ L := by
  rw [← Finset.mul_sum, Finset.sum_boole]
  have hc := mask_count q n L hq x
  have hc' : ((univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card : ℝ) ≤
      (2 : ℝ) ^ L / (q : ℝ) ^ n + 1 := by
    have h1 : ((2 ^ L / q ^ n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (q : ℝ) ^ n + 1 := by
      push_cast
      have := Nat.cast_div_le (α := ℝ) (m := 2 ^ L) (n := q ^ n)
      push_cast at this
      linarith
    exact le_trans (by exact_mod_cast hc) h1
  have h2 : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  calc ((2 : ℝ) ^ L)⁻¹ * ((univ.filter fun R : Fin L → Bool => maskOf q n (List.ofFn R) = x).card : ℝ)
      ≤ ((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ L / (q : ℝ) ^ n + 1) :=
        mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = 1 / (q : ℝ) ^ n + 1 / (2 : ℝ) ^ L := by field_simp

/-! ### Decoding -/

lemma fixedBits_succ (w x : ℕ) :
    AvoidPlast.fixedBits (w + 1) x = Nat.testBit x 0 :: AvoidPlast.fixedBits w (x / 2) := by
  simp only [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.testBit_succ]

lemma fixedBits_length (w x : ℕ) : (AvoidPlast.fixedBits w x).length = w := by
  simp [AvoidPlast.fixedBits]

lemma bitsVal_fixedBits : ∀ (w x : ℕ), x < 2 ^ w → bitsVal (AvoidPlast.fixedBits w x) = x
  | 0, x, h => by simp [AvoidPlast.fixedBits, bitsVal] at h ⊢; omega
  | w + 1, x, h => by
      rw [fixedBits_succ, bitsVal_cons, bitsVal_fixedBits w (x / 2) (by rw [pow_succ] at h; omega)]
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> simp [h2] <;> omega

lemma chunk_take_drop (w : ℕ) : ∀ (L : List (List Bool)) (j : ℕ), (∀ l ∈ L, l.length = w) →
    (hj : j < L.length) → ((L.flatten).drop (j * w)).take w = L[j]
  | [], j, _, hj => by simp at hj
  | l :: L, 0, hL, _ => by
      simp only [List.flatten_cons, zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hL l (by simp)]), List.take_of_length_le
        (by rw [hL l (by simp)])]
  | l :: L, j + 1, hL, hj => by
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hl : l.length = w := hL l (by simp)
      rw [show (j + 1) * w = l.length + j * w by rw [hl]; ring, List.drop_append]
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
      simp only [Nat.add_sub_cancel_left]
      exact chunk_take_drop w L j (fun l' h' => hL l' (by simp [h'])) (by simpa using hj)

lemma decodeVec_encVec (q n : ℕ) [NeZero q] (v : Fin n → ZMod q) :
    decodeVec q n (encVec q v) = v := by
  funext j
  simp only [decodeVec, encVec]
  rw [chunk_take_drop (Nat.clog 2 q) _ j (by simp [fixedBits_length]) (by simp)]
  simp only [List.getElem_ofFn]
  rw [bitsVal_fixedBits]
  · exact ZMod.natCast_zmod_val (v j)
  · exact lt_of_lt_of_le (ZMod.val_lt (v j)) (Nat.le_pow_clog (by norm_num) q)

end CityLWE.Agree

end S_Work_Mask

-- ===== Work/Struct =====
section S_Work_Struct

set_option autoImplicit false
open Finset QAlgorithms.Complexity PPSLattice

namespace CityLWE.Agree

/-! ### Equivalences splitting the experiment into two blocks -/

/-- Gluing two column blocks. -/
def matJoin (q n m : ℕ) : Mat q n m × Mat q n m ≃ Mat q n (m + m) where
  toFun p := Matrix.of fun i => Fin.append (p.1 i) (p.2 i)
  invFun A := (colL A, colR A)
  left_inv p := by
    ext i j
    · simp only [colL, Matrix.of_apply, Fin.append_left]
    · simp only [colR, Matrix.of_apply, Fin.append_right]
  right_inv A := by
    ext i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [colL, Matrix.of_apply, Fin.append_left]
    · simp only [colR, Matrix.of_apply, Fin.append_right]

lemma coin_ofFn {P L : ℕ} (h : P + P + (L + L) = 2 * P + 2 * L)
    (x : ((Fin P → Bool) × (Fin P → Bool)) × ((Fin L → Bool) × (Fin L → Bool))) :
    List.ofFn (((Equiv.prodCongr (Fin.appendEquiv P P) (Fin.appendEquiv L L)).trans
      ((Fin.appendEquiv (P + P) (L + L)).trans
        (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)))) x) =
      List.ofFn x.1.1 ++ List.ofFn x.1.2 ++ (List.ofFn x.2.1 ++ List.ofFn x.2.2) := by
  have key : ∀ f : Fin (P + P + (L + L)) → Bool,
      List.ofFn ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) f) = List.ofFn f :=
    fun f => (List.ofFn_congr h f).symm
  rw [Equiv.trans_apply, Equiv.trans_apply, key]
  simp [Fin.appendEquiv, List.ofFn_fin_append]

/-- Coins of the test: `c₁, c₂, R₁, R₂`. -/
def coinEquiv (P L : ℕ) :
    ((Fin P → Bool) × (Fin P → Bool)) × ((Fin L → Bool) × (Fin L → Bool)) ≃
      (Fin (2 * P + 2 * L) → Bool) :=
  (Equiv.prodCongr (Fin.appendEquiv P P) (Fin.appendEquiv L L)).trans
    ((Fin.appendEquiv (P + P) (L + L)).trans
      (Equiv.arrowCongr (finCongr (by ring)) (Equiv.refl Bool)))

lemma coinEquiv_ofFn (P L : ℕ) (x) :
    List.ofFn (coinEquiv P L x) =
      List.ofFn x.1.1 ++ List.ofFn x.1.2 ++ (List.ofFn x.2.1 ++ List.ofFn x.2.2) :=
  coin_ofFn _ x

lemma coins_split (P L : ℕ) (l₁ l₂ r₁ r₂ : List Bool) (h₁ : l₁.length = P) (h₂ : l₂.length = P)
    (h₃ : r₁.length = L) (h₄ : r₂.length = L) :
    (l₁ ++ l₂ ++ (r₁ ++ r₂)).take P = l₁ ∧
    ((l₁ ++ l₂ ++ (r₁ ++ r₂)).drop P).take P = l₂ ∧
    ((l₁ ++ l₂ ++ (r₁ ++ r₂)).drop (2 * P)).take L = r₁ ∧
    ((l₁ ++ l₂ ++ (r₁ ++ r₂)).drop (2 * P + L)).take L = r₂ := by
  have hl : (l₁ ++ l₂).length = 2 * P := by simp [h₁, h₂]; ring
  have hl' : (l₁ ++ l₂ ++ r₁).length = 2 * P + L := by simp [h₁, h₂, h₃]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' h₁]
  · rw [List.append_assoc, List.drop_left' h₁, List.take_left' h₂]
  · rw [List.drop_left' hl, List.take_left' h₃]
  · rw [← List.append_assoc, List.drop_left' hl', List.take_of_length_le (le_of_eq h₄)]

/-! ### The search success probability as a sum -/

/-- The move of one activation of `S` on `A, b` with coins `c`. -/
def reply (q n m P : ℕ) (Sf : Str → Str) (A : Mat q n m) (b : Vec q m) (c : List Bool) : Str :=
  ((BeyondDS.untup (Sf (BeyondDS.tup
    [encNat n, [], BeyondDS.tup [encMat q A, encVec q b], c]))).getD 1 []).take P

lemma maskedGuess_eq (q n m P : ℕ) (Sf : Str → Str) (A : Mat q n m) (b : Vec q m)
    (r : Vec q n) (c : List Bool) :
    maskedGuess q n m P Sf A b r c = decodeVec q n (reply q n m P Sf A (rhs A r b) c) - r := rfl

lemma activate_map_toReal (S : RestrictedDec.Adversary) (lam : ℕ) (inp : Str)
    (k : Str × Str → Bool) :
    (((S.activate lam [] inp).map k) true).toReal =
      ∑ c : Fin (S.p.eval lam) → Bool, ((2 : ℝ) ^ (S.p.eval lam))⁻¹ *
        (if k (((BeyondDS.untup (S.f (BeyondDS.tup [encNat lam, [], inp, List.ofFn c]))).getD 0
            []).take (S.p.eval lam),
          ((BeyondDS.untup (S.f (BeyondDS.tup [encNat lam, [], inp, List.ofFn c]))).getD 1
            []).take (S.p.eval lam)) then 1 else 0) := by
  rw [RestrictedDec.Adversary.activate, PMF.map_comp, toReal_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PMF.uniformOfFintype_apply]
  simp only [Function.comp_apply]
  by_cases h : k (((BeyondDS.untup (S.f (BeyondDS.tup [encNat lam, [], inp, List.ofFn c]))).getD 0
            []).take (S.p.eval lam),
          ((BeyondDS.untup (S.f (BeyondDS.tup [encNat lam, [], inp, List.ofFn c]))).getD 1
            []).take (S.p.eval lam)) <;> simp [h]

lemma searchProb_eq (q n m : ℕ) [NeZero q] (χ : PMF (ZMod q)) (S : RestrictedDec.Adversary) :
    searchProb q n m n χ S =
      ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n *
        ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
          ∑ c : Fin (S.p.eval n) → Bool, ((2 : ℝ) ^ (S.p.eval n))⁻¹ *
            (if reply q n m (S.p.eval n) S.f A (rhs A s e) (List.ofFn c) = encVec q s
              then 1 else 0) := by
  simp only [searchProb, joint, PMF.bind_bind, PMF.bind_map, toReal_bind]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [uniformMat_toReal]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [iidVec_uniform_toReal]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [iidVec_toReal]
  congr 1
  simp only [Function.comp_apply]
  rw [activate_map_toReal]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [reply, decide_eq_true_eq]
  rfl

end CityLWE.Agree

end S_Work_Struct

-- ===== Rec/NU =====
section S_Rec_NU

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

lemma ofFn_testBit (L v : ℕ) : List.ofFn (fun i : Fin L => v.testBit i) = AvoidPlast.fixedBits L v := by
  apply List.ext_getElem
  · simp [fixedBits_length]
  · intro j h1 h2; simp [AvoidPlast.fixedBits]

/-- Residue classes in `[0, 2^L)`: between `⌊2^L/q⌋` and `⌊2^L/q⌋ + 1` points. -/
lemma count_bounds (q L : ℕ) (hq : 0 < q) (x : ZMod q) :
    2 ^ L / q ≤ (univ.filter fun σ : Fin L → Bool => bitsZq q (List.ofFn σ) = x).card ∧
    (univ.filter fun σ : Fin L → Bool => bitsZq q (List.ofFn σ) = x).card ≤ 2 ^ L / q + 1 := by
  haveI : NeZero q := ⟨hq.ne'⟩
  have hval : ∀ σ : Fin L → Bool, bitsZq q (List.ofFn σ) = x ↔
      bitsVal (List.ofFn σ) % q = x.val := by
    intro σ
    rw [bitsZq]
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ZMod.val_lt x)]
  constructor
  · calc 2 ^ L / q = (Finset.range (2 ^ L / q)).card := (Finset.card_range _).symm
      _ ≤ _ := by
        refine Finset.card_le_card_of_injOn
          (fun t => fun i : Fin L => (t * q + x.val).testBit i) ?_ ?_
        · intro t ht
          simp only [Finset.coe_range, Set.mem_Iio] at ht
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          rw [hval, ofFn_testBit, bitsVal_fixedBits]
          · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          · have h1 : (t + 1) * q ≤ 2 ^ L / q * q := Nat.mul_le_mul_right _ ht
            have h2 := Nat.div_mul_le_self (2 ^ L) q
            have h3 := ZMod.val_lt x
            nlinarith
        · intro t₁ h₁ t₂ h₂ he
          simp only [Finset.coe_range, Set.mem_Iio] at h₁ h₂
          have hv := congrArg (fun σ : Fin L → Bool => bitsVal (List.ofFn σ)) he
          simp only [ofFn_testBit] at hv
          have hlt : ∀ t, t < 2 ^ L / q → t * q + x.val < 2 ^ L := by
            intro t ht
            have h1 : (t + 1) * q ≤ 2 ^ L / q * q := Nat.mul_le_mul_right _ ht
            have h2 := Nat.div_mul_le_self (2 ^ L) q
            have h3 := ZMod.val_lt x
            nlinarith
          rw [bitsVal_fixedBits _ _ (hlt t₁ h₁), bitsVal_fixedBits _ _ (hlt t₂ h₂)] at hv
          have := Nat.eq_of_mul_eq_mul_right hq (by omega : t₁ * q = t₂ * q)
          exact this
  · calc _ ≤ (Finset.range (2 ^ L / q + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun σ => bitsVal (List.ofFn σ) / q) ?_ ?_
          · intro σ _
            simp only [Finset.coe_range, Set.mem_Iio]
            have hlt := bitsVal_lt (List.ofFn σ)
            rw [List.length_ofFn] at hlt
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
          · intro σ₁ h₁ σ₂ h₂ hdiv
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
              hval] at h₁ h₂
            have hv : bitsVal (List.ofFn σ₁) = bitsVal (List.ofFn σ₂) := by
              simp only at hdiv
              rw [← Nat.div_add_mod (bitsVal (List.ofFn σ₁)) q,
                ← Nat.div_add_mod (bitsVal (List.ofFn σ₂)) q, hdiv, h₁, h₂]
            exact List.ofFn_injective (bitsVal_inj _ _ (by simp) hv)
      _ = 2 ^ L / q + 1 := Finset.card_range _

/-- The law of an `L`-bit value reduced mod `q`. -/
noncomputable def rho (q L : ℕ) (x : ZMod q) : ℝ :=
  ∑ σ : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ * (if bitsZq q (List.ofFn σ) = x then 1 else 0)

lemma rho_nonneg (q L : ℕ) (x : ZMod q) : 0 ≤ rho q L x :=
  Finset.sum_nonneg fun σ _ => by positivity

lemma rho_sum (q L : ℕ) [NeZero q] : ∑ x : ZMod q, rho q L x = 1 := by
  unfold rho
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Fin L → Bool, ∑ x : ZMod q,
      ((2 : ℝ) ^ L)⁻¹ * (if bitsZq q (List.ofFn σ) = x then 1 else 0) = ((2 : ℝ) ^ L)⁻¹ := by
    intro σ; rw [← Finset.mul_sum]; simp
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma rho_close (q L : ℕ) (hq : 0 < q) (x : ZMod q) :
    |rho q L x - 1 / q| ≤ 1 / (2 : ℝ) ^ L := by
  obtain ⟨h1, h2⟩ := count_bounds q L hq x
  have hr : rho q L x =
      ((univ.filter fun σ : Fin L → Bool => bitsZq q (List.ofFn σ) = x).card : ℝ) / 2 ^ L := by
    rw [rho, ← Finset.mul_sum, Finset.sum_boole, div_eq_inv_mul]
  set c := (univ.filter fun σ : Fin L → Bool => bitsZq q (List.ofFn σ) = x).card
  set M : ℕ := 2 ^ L with hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by rw [hM]; positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hfl : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / q := by
    rw [le_div_iff₀ hqpos]; exact_mod_cast Nat.div_mul_le_self M q
  have hfl2 : (M : ℝ) / q < ((M / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqpos]
    have := Nat.lt_div_mul_add (a := M) hq
    have : (M : ℝ) < ((M / q * q + q : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hc1 : ((M / q : ℕ) : ℝ) ≤ c := by exact_mod_cast h1
  have hc2 : (c : ℝ) ≤ ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  have hpow : (2 : ℝ) ^ L = M := by rw [hM]; push_cast; ring
  rw [hr, hpow, abs_le]
  have e1 : 1 / (q : ℝ) = ((M : ℝ) / q) / M := by field_simp
  rw [e1]
  constructor
  · rw [← sub_nonneg]
    have : (c : ℝ) / M - (M : ℝ) / q / M - -(1 / (M : ℝ)) = ((c : ℝ) - M / q + 1) / M := by
      field_simp; ring
    rw [this]; apply div_nonneg _ hMpos.le; linarith
  · rw [← sub_nonneg]
    have : 1 / (M : ℝ) - ((c : ℝ) / M - (M : ℝ) / q / M) = (1 - c + M / q) / M := by
      field_simp; ring
    rw [this]; apply div_nonneg _ hMpos.le; linarith

/-- L¹ distance of product laws is at most the sum of the L¹ distances. -/
lemma prod_l1 {α : Type} [Fintype α] (ρ π : α → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (hπ : ∀ x, 0 ≤ π x)
    (hρ1 : ∑ x, ρ x = 1) (hπ1 : ∑ x, π x = 1) :
    ∀ m : ℕ, ∑ u : Fin m → α, |∏ j, ρ (u j) - ∏ j, π (u j)| ≤ m * ∑ x, |ρ x - π x|
  | 0 => by simp
  | m + 1 => by
      have ih := prod_l1 ρ π hρ hπ hρ1 hπ1 m
      have hsplit : ∀ F : (Fin (m + 1) → α) → ℝ, ∑ u, F u = ∑ x, ∑ u' : Fin m → α, F (Fin.cons x u') :=
        fun F => by
          rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp, Fintype.sum_prod_type]
          rfl
      rw [hsplit]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hA : ∑ u' : Fin m → α, ∏ j, ρ (u' j) = 1 := by
        rw [← Fintype.prod_sum (fun _ x => ρ x)]; simp [hρ1]
      have hstep : ∀ x (u' : Fin m → α),
          |ρ x * ∏ j, ρ (u' j) - π x * ∏ j, π (u' j)| ≤
            |ρ x - π x| * ∏ j, ρ (u' j) + π x * |∏ j, ρ (u' j) - ∏ j, π (u' j)| := by
        intro x u'
        have hp : 0 ≤ ∏ j, ρ (u' j) := Finset.prod_nonneg fun j _ => hρ _
        calc |ρ x * ∏ j, ρ (u' j) - π x * ∏ j, π (u' j)|
            = |(ρ x - π x) * ∏ j, ρ (u' j) + π x * (∏ j, ρ (u' j) - ∏ j, π (u' j))| := by
              congr 1; ring
          _ ≤ |(ρ x - π x) * ∏ j, ρ (u' j)| + |π x * (∏ j, ρ (u' j) - ∏ j, π (u' j))| :=
              abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (hπ x)]
      calc ∑ x, ∑ u' : Fin m → α, |ρ x * ∏ j, ρ (u' j) - π x * ∏ j, π (u' j)|
          ≤ ∑ x, ∑ u' : Fin m → α,
              (|ρ x - π x| * ∏ j, ρ (u' j) + π x * |∏ j, ρ (u' j) - ∏ j, π (u' j)|) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u' _ => hstep x u'
        _ = ∑ x, (|ρ x - π x| + π x * ∑ u' : Fin m → α, |∏ j, ρ (u' j) - ∏ j, π (u' j)|) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA, mul_one]
        _ ≤ ∑ x, (|ρ x - π x| + π x * (m * ∑ y, |ρ y - π y|)) :=
            Finset.sum_le_sum fun x _ => by
              have := mul_le_mul_of_nonneg_left ih (hπ x)
              linarith
        _ = ((m + 1 : ℕ) : ℝ) * ∑ x, |ρ x - π x| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ1]; push_cast; ring

end CityLWE.Rec

end S_Rec_NU

-- ===== Rec/Cheb =====
section S_Rec_Cheb

set_option autoImplicit false
open Finset

namespace CityLWE.Rec

variable {Ω : Type} [Fintype Ω]

/-- Expectation of a product of one-coordinate factors under a product law. -/
lemma prod_expect (w : Ω → ℝ) (T : ℕ) (f : Fin T → Ω → ℝ) :
    ∑ ω : Fin T → Ω, ∏ l, (w (ω l) * f l (ω l)) = ∏ l, ∑ x, w x * f l x :=
  (Fintype.prod_sum (fun l x => w x * f l x)).symm

lemma pair_expect (w : Ω → ℝ) (hw1 : ∑ x, w x = 1) (Y : Ω → ℝ) (T : ℕ) (j j' : Fin T) :
    ∑ ω : Fin T → Ω, (∏ l, w (ω l)) * (Y (ω j) * Y (ω j')) =
      if j = j' then ∑ x, w x * Y x ^ 2 else (∑ x, w x * Y x) ^ 2 := by
  classical
  have key : ∀ ω : Fin T → Ω, (∏ l, w (ω l)) * (Y (ω j) * Y (ω j')) =
      ∏ l, (w (ω l) * ((if l = j then Y (ω l) else 1) * (if l = j' then Y (ω l) else 1))) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  simp only [key]
  rw [prod_expect w T (fun l x => (if l = j then Y x else 1) * (if l = j' then Y x else 1))]
  by_cases h : j = j'
  · subst h
    rw [if_pos rfl, Finset.prod_eq_single j]
    · refine Finset.sum_congr rfl fun x _ => by simp [sq]
    · intro l _ hl; simp [hl, hw1]
    · simp
  · rw [if_neg h, Finset.prod_eq_mul j j' h]
    · simp only [if_neg h, if_neg (Ne.symm h), mul_one, one_mul, if_true]; ring
    · intro l _ hl
      simp [hl.1, hl.2, hw1]
    · simp
    · simp

/-- **Chebyshev for i.i.d. bits.** -/
theorem cheb (w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (X : Ω → ℝ)
    (hX0 : ∀ x, 0 ≤ X x) (hX1 : ∀ x, X x ≤ 1) (T : ℕ) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) :
    ∑ ω : Fin T → Ω, (∏ l, w (ω l)) *
        (if (T : ℝ) * δ ≤ |∑ j, X (ω j) - T * ∑ x, w x * X x| then 1 else 0) ≤
      1 / (4 * T * δ ^ 2) := by
  set μ := ∑ x, w x * X x with hμ
  set Y : Ω → ℝ := fun x => X x - μ with hY
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hden : (0 : ℝ) < ((T : ℝ) * δ) ^ 2 := by positivity
  have hW : ∀ ω : Fin T → Ω, 0 ≤ ∏ l, w (ω l) := fun ω => Finset.prod_nonneg fun l _ => hw0 _
  have hsum : ∀ ω : Fin T → Ω, ∑ j, X (ω j) - T * μ = ∑ j, Y (ω j) := by
    intro ω; simp only [hY, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  -- indicator ≤ square / (Tδ)²
  have hind : ∀ ω : Fin T → Ω,
      (if (T : ℝ) * δ ≤ |∑ j, X (ω j) - T * μ| then (1 : ℝ) else 0) ≤
        (∑ j, Y (ω j)) ^ 2 / ((T : ℝ) * δ) ^ 2 := by
    intro ω
    split_ifs with h
    · rw [le_div_iff₀ hden, one_mul, ← hsum ω]
      have := pow_le_pow_left₀ (by positivity) h 2
      rwa [sq_abs] at this
    · positivity
  have hEY : ∑ x, w x * Y x = 0 := by
    simp only [hY, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hμ]; ring
  have hVar : ∑ x, w x * Y x ^ 2 ≤ 1 / 4 := by
    have h1 : ∑ x, w x * Y x ^ 2 = ∑ x, w x * X x ^ 2 - μ ^ 2 := by
      have : ∀ x, w x * Y x ^ 2 = w x * X x ^ 2 - 2 * μ * (w x * X x) + μ ^ 2 * w x := by
        intro x; simp only [hY]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, ← hμ]
      ring
    have h2 : ∑ x, w x * X x ^ 2 ≤ μ := by
      rw [hμ]; refine Finset.sum_le_sum fun x _ => ?_
      have := hw0 x
      have : X x ^ 2 ≤ X x := by nlinarith [hX0 x, hX1 x]
      nlinarith
    nlinarith [sq_nonneg (μ - 1 / 2)]
  have hsecond : ∑ ω : Fin T → Ω, (∏ l, w (ω l)) * (∑ j, Y (ω j)) ^ 2 ≤ T * (1 / 4) := by
    have : ∀ ω : Fin T → Ω, (∏ l, w (ω l)) * (∑ j, Y (ω j)) ^ 2 =
        ∑ j, ∑ j', (∏ l, w (ω l)) * (Y (ω j) * Y (ω j')) := by
      intro ω; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [fun j => Finset.sum_comm (s := (univ : Finset (Fin T → Ω))) (t := (univ : Finset (Fin T)))
      (f := fun ω j' => (∏ l, w (ω l)) * (Y (ω j) * Y (ω j')))]
    simp only [pair_expect w hw1 Y T, hEY]
    have hc : ∀ j : Fin T, ∑ j' : Fin T,
        (if j = j' then ∑ x, w x * Y x ^ 2 else (0 : ℝ) ^ 2) = ∑ x, w x * Y x ^ 2 :=
      fun j => by simp
    simp only [hc]
    calc ∑ _j : Fin T, ∑ x, w x * Y x ^ 2 ≤ ∑ _j : Fin T, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun _ _ => hVar
      _ = T * (1 / 4) := by simp
  calc _ ≤ ∑ ω : Fin T → Ω, (∏ l, w (ω l)) * ((∑ j, Y (ω j)) ^ 2 / ((T : ℝ) * δ) ^ 2) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hind ω) (hW ω)
    _ = (∑ ω : Fin T → Ω, (∏ l, w (ω l)) * (∑ j, Y (ω j)) ^ 2) / ((T : ℝ) * δ) ^ 2 := by
        rw [Finset.sum_div]; congr 1; funext ω; ring
    _ ≤ (T * (1 / 4)) / ((T : ℝ) * δ) ^ 2 := div_le_div_of_nonneg_right hsecond hden.le
    _ = 1 / (4 * T * δ ^ 2) := by field_simp

end CityLWE.Rec

end S_Rec_Cheb

-- ===== Rec/Shift =====
section S_Rec_Shift

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

/-- Coins of `m` shift residues, as a function of `m` blocks of `Lb` coins. -/
def blockEquiv (m Lb : ℕ) : (Fin m → Fin Lb → Bool) ≃ (Fin (m * Lb) → Bool) :=
  (Equiv.curry (Fin m) (Fin Lb) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

lemma chunk_blockEquiv (m Lb : ℕ) (τ : Fin m → Fin Lb → Bool) (j : Fin m) :
    ((List.ofFn (blockEquiv m Lb τ)).drop ((j : ℕ) * Lb)).take Lb = List.ofFn (τ j) := by
  have hj := j.isLt
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have : Lb ≤ m * Lb - j * Lb := by
      rw [← Nat.sub_mul]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro b h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    simp only [List.length_ofFn] at h2
    simp only [blockEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_apply, Equiv.curry_symm_apply, Function.uncurry_apply_pair]
    have : finProdFinEquiv.symm ⟨(j : ℕ) * Lb + b, by
        have : (j : ℕ) * Lb + b < (j + 1) * Lb := by rw [Nat.add_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hj)⟩ = (j, ⟨b, h2⟩) := by
      rw [Equiv.symm_apply_eq]; ext; simp [finProdFinEquiv]; ring
    rw [this]
    rfl

lemma runShift_blockEquiv (q m Lb : ℕ) (τ : Fin m → Fin Lb → Bool) (rest : List Bool) :
    runShift q m Lb (List.ofFn (blockEquiv m Lb τ) ++ rest) =
      fun j => bitsZq q (List.ofFn (τ j)) := by
  funext j
  simp only [runShift]
  congr 1
  have hj := j.isLt
  have hle : (j : ℕ) * Lb + Lb ≤ (List.ofFn (blockEquiv m Lb τ)).length := by
    simp only [List.length_ofFn]
    have : (j : ℕ) * Lb + Lb = (j + 1) * Lb := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hj
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp at hle ⊢; omega),
    chunk_blockEquiv]

lemma sum_blockEquiv (m Lb : ℕ) (F : (Fin (m * Lb) → Bool) → ℝ) :
    ∑ σ, ((2 : ℝ) ^ (m * Lb))⁻¹ * F σ =
      ∑ τ : Fin m → Fin Lb → Bool, (∏ _j : Fin m, ((2 : ℝ) ^ Lb)⁻¹) * F (blockEquiv m Lb τ) := by
  rw [← (blockEquiv m Lb).sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul, mul_comm Lb m]

/-- Grouping a product law by the residues it produces. -/
lemma sum_group (q m Lb : ℕ) [NeZero q] (F : Vec q m → ℝ) :
    ∑ τ : Fin m → Fin Lb → Bool, (∏ _j : Fin m, ((2 : ℝ) ^ Lb)⁻¹) *
        F (fun j => bitsZq q (List.ofFn (τ j))) =
      ∑ u : Vec q m, (∏ j, rho q Lb (u j)) * F u := by
  classical
  simp only [rho]
  have : ∀ u : Vec q m, (∏ j, ∑ σ : Fin Lb → Bool, ((2 : ℝ) ^ Lb)⁻¹ *
      (if bitsZq q (List.ofFn σ) = u j then 1 else 0)) * F u =
      ∑ τ : Fin m → Fin Lb → Bool, (∏ _j : Fin m, ((2 : ℝ) ^ Lb)⁻¹) *
        ((if (fun j => bitsZq q (List.ofFn (τ j))) = u then 1 else 0) * F u) := by
    intro u
    rw [Fintype.prod_sum (fun j σ => ((2 : ℝ) ^ Lb)⁻¹ *
      (if bitsZq q (List.ofFn σ) = u j then 1 else 0)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_boole]
    by_cases h : (fun j => bitsZq q (List.ofFn (τ j))) = u
    · have h' : ∀ j, bitsZq q (List.ofFn (τ j)) = u j := fun j => congrFun h j
      simp [h, h']
    · have h' : ¬ ∀ j, bitsZq q (List.ofFn (τ j)) = u j := fun hh => h (funext hh)
      simp [h, h']
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp

/-- **Near-uniform shifts.** For `d ≠ 0`, shifting `c` by `d·l` with `l` read from `m·Lb` fair
coins is within `m q / 2^Lb` of a uniform label vector, for every `[0,1]`-valued test. -/
theorem shift_close (q m Lb : ℕ) (hq : q.Prime) [NeZero q] (c : Vec q m) (d : ZMod q) (hd : d ≠ 0)
    (h : Vec q m → ℝ) (h0 : ∀ u, 0 ≤ h u) (h1 : ∀ u, h u ≤ 1) (rest : (Fin (m * Lb) → Bool) → List Bool) :
    |∑ σ : Fin (m * Lb) → Bool, ((2 : ℝ) ^ (m * Lb))⁻¹ *
        h (fun j => c j + runShift q m Lb (List.ofFn σ ++ rest σ) j * d) -
      ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * h u| ≤ m * q / (2 : ℝ) ^ Lb := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq0 : 0 < q := hq.pos
  rw [sum_blockEquiv m Lb (fun σ => h (fun j => c j + runShift q m Lb (List.ofFn σ ++ rest σ) j * d))]
  simp only [runShift_blockEquiv]
  rw [sum_group q m Lb (fun u => h (fun j => c j + u j * d))]
  -- reindex the uniform sum by `u ↦ c + d u`
  have hbij : ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * h u =
      ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * h (fun j => c j + u j * d) := by
    let e : Vec q m ≃ Vec q m :=
      { toFun := fun u j => c j + u j * d
        invFun := fun v j => (v j - c j) * d⁻¹
        left_inv := fun u => by funext j; field_simp; ring
        right_inv := fun v => by funext j; field_simp; ring }
    exact (e.sum_comp (fun u => (q : ℝ)⁻¹ ^ m * h u)).symm
  rw [hbij, ← Finset.sum_sub_distrib]
  have hπ : ∀ u : Vec q m, (q : ℝ)⁻¹ ^ m = ∏ j : Fin m, (fun _ : ZMod q => (q : ℝ)⁻¹) (u j) := by
    intro u; simp
  calc |∑ u : Vec q m, ((∏ j, rho q Lb (u j)) * h (fun j => c j + u j * d) -
          (q : ℝ)⁻¹ ^ m * h (fun j => c j + u j * d))|
      ≤ ∑ u : Vec q m, |∏ j, rho q Lb (u j) - ∏ j : Fin m, (fun _ : ZMod q => (q : ℝ)⁻¹) (u j)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
        rw [← sub_mul, abs_mul, hπ u]
        have := h0 (fun j => c j + u j * d)
        have := h1 (fun j => c j + u j * d)
        rw [abs_of_nonneg (h0 _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (h1 _)
    _ ≤ m * ∑ x : ZMod q, |rho q Lb x - (q : ℝ)⁻¹| :=
        prod_l1 (rho q Lb) (fun _ => (q : ℝ)⁻¹) (rho_nonneg q Lb) (fun _ => by positivity)
          (rho_sum q Lb) (by simp [ZMod.card]) m
    _ ≤ m * ∑ _x : ZMod q, 1 / (2 : ℝ) ^ Lb := by
        gcongr with x
        have := rho_close q Lb hq0 x
        rwa [one_div] at this
    _ = m * q / (2 : ℝ) ^ Lb := by simp [ZMod.card]; ring

end CityLWE.Rec

end S_Rec_Shift

-- ===== Rec/Marg =====
section S_Rec_Marg

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

/-! ### Marginals of the sampling laws on blocks -/

/-- Restricting fair coins along an injection gives fair coins. -/
lemma coin_marg {K M : ℕ} (ι : Fin M → Fin K) (hι : Function.Injective ι)
    (G : (Fin M → Bool) → ℝ) :
    ∑ c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ * G (fun t => c (ι t)) =
      ∑ d : Fin M → Bool, ((2 : ℝ) ^ M)⁻¹ * G d := by
  classical
  let p : Fin K → Prop := fun k => k ∈ Set.range ι
  let e1 := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  let eR : Fin M ≃ {k // p k} := Equiv.ofInjective ι hι
  have hc : ∀ c : Fin K → Bool, (fun t => c (ι t)) = (fun t => (e1 c).1 (eR t)) := by
    intro c; funext t; rfl
  simp only [hc]
  rw [e1.sum_comp (fun x => ((2 : ℝ) ^ K)⁻¹ * G (fun t => x.1 (eR t))), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← (Equiv.arrowCongr eR (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd : (fun t => (Equiv.arrowCongr eR (Equiv.refl Bool)) d (eR t)) = d := by
    funext t; simp [Equiv.arrowCongr_apply]
  rw [hd]
  have hcardR : Fintype.card {k // p k} = M := by
    rw [← Fintype.card_congr eR, Fintype.card_fin]
  have hcard : Fintype.card ({k // ¬ p k} → Bool) = 2 ^ (K - M) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      hcardR]
  have hMK : M ≤ K := by
    have := Fintype.card_le_of_injective ι hι
    simpa using this
  rw [hcard, ← mul_assoc]
  congr 1
  have h2 : (2 : ℝ) ^ K = 2 ^ (K - M) * 2 ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hMK]
  rw [h2, mul_inv]
  push_cast
  field_simp

/-- The coins of the `T` runs of test `u`, each of `R` coins. -/
def segT (u T R K : ℕ) (h : (u + 1) * T * R ≤ K) (c : Fin K → Bool) : Fin T → Fin R → Bool :=
  fun j t => c ⟨u * T * R + (finProdFinEquiv (j, t) : ℕ), by
    have h1 := (finProdFinEquiv (j, t)).isLt
    have : (u + 1) * T * R = u * T * R + T * R := by ring
    omega⟩

lemma ofFn_segT (u T R K : ℕ) (h : (u + 1) * T * R ≤ K) (c : Fin K → Bool) (j : Fin T) :
    List.ofFn (segT u T R K h c j) = runCoins R (u * T + (j : ℕ)) (List.ofFn c) := by
  have hj := j.isLt
  have hle : (u * T + (j : ℕ)) * R + R ≤ K := by
    have : (u * T + (j : ℕ)) * R + R = (u * T + (j + 1)) * R := by ring
    rw [this]
    calc (u * T + (j + 1)) * R ≤ (u * T + T) * R := Nat.mul_le_mul_right _ (by omega)
      _ = (u + 1) * T * R := by ring
      _ ≤ K := h
  apply List.ext_getElem
  · simp only [runCoins, List.length_take, List.length_drop, List.length_ofFn]; omega
  · intro t h1 h2
    simp only [runCoins, List.getElem_take, List.getElem_drop, List.getElem_ofFn, segT]
    congr 1
    ext
    simp only [List.length_ofFn] at h1
    simp [finProdFinEquiv]
    ring

lemma coin_segT (u T R K : ℕ) (h : (u + 1) * T * R ≤ K) (G : (Fin T → Fin R → Bool) → ℝ) :
    ∑ c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ * G (segT u T R K h c) =
      ∑ τ : Fin T → Fin R → Bool, (∏ _j : Fin T, ((2 : ℝ) ^ R)⁻¹) * G τ := by
  let ι : Fin (T * R) → Fin K := fun x => ⟨u * T * R + x, by
    have h1 := x.isLt
    have : (u + 1) * T * R = u * T * R + T * R := by ring
    omega⟩
  have hι : Function.Injective ι := by
    intro x y hxy
    simp only [ι, Fin.mk.injEq] at hxy
    exact Fin.ext (by omega)
  have hseg : ∀ c : Fin K → Bool, segT u T R K h c =
      (fun j t => (fun x => c (ι x)) (finProdFinEquiv (j, t))) := fun c => rfl
  simp only [hseg]
  rw [coin_marg ι hι (fun d => G (fun j t => d (finProdFinEquiv (j, t))))]
  rw [sum_blockEquiv T R (fun d => G (fun j t => d (finProdFinEquiv (j, t))))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 2
  funext j t
  simp [blockEquiv, Equiv.arrowCongr_apply]

/-- Splitting a matrix with `T·m` columns into `T` column blocks. -/
def matBlocks (q n T m : ℕ) : Mat q n (T * m) ≃ (Fin T → Mat q n m) where
  toFun A j := blockA A j
  invFun B := Matrix.of fun i c => B (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2
  left_inv A := by
    ext i c
    simp only [blockA, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv B := by
    funext j
    ext i c
    simp only [blockA, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Splitting a vector of length `T·m` into `T` blocks. -/
def vecBlocks (q T m : ℕ) : Vec q (T * m) ≃ (Fin T → Vec q m) where
  toFun e j := blockB e j
  invFun E c := E (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
  left_inv e := by
    funext c
    simp only [blockB, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv E := by
    funext j c
    simp only [blockB, Equiv.symm_apply_apply]

lemma mat_marg (q n T m : ℕ) [NeZero q] (G : (Fin T → Mat q n m) → ℝ) :
    ∑ A : Mat q n (T * m), (q : ℝ)⁻¹ ^ (n * (T * m)) * G (fun j => blockA A j) =
      ∑ B : Fin T → Mat q n m, (∏ _j : Fin T, (q : ℝ)⁻¹ ^ (n * m)) * G B := by
  rw [← (matBlocks q n T m).symm.sum_comp]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  congr 1
  · congr 1; ring
  · congr 1
    exact (matBlocks q n T m).apply_symm_apply B

lemma vec_marg (q T m : ℕ) [NeZero q] (w : ZMod q → ℝ) (G : (Fin T → Vec q m) → ℝ) :
    ∑ e : Vec q (T * m), (∏ x, w (e x)) * G (fun j => blockB e j) =
      ∑ E : Fin T → Vec q m, (∏ j, ∏ c, w (E j c)) * G E := by
  rw [← (vecBlocks q T m).symm.sum_comp]
  refine Finset.sum_congr rfl fun E _ => ?_
  congr 1
  · rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [vecBlocks, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  · congr 1
    exact (vecBlocks q T m).apply_symm_apply E

lemma blockB_rhs {q n T m : ℕ} (A : Mat q n (T * m)) (s : Vec q n) (e : Vec q (T * m))
    (j : Fin T) : blockB (rhs A s e) j = rhs (blockA A j) s (blockB e j) := rfl

end CityLWE.Rec

end S_Rec_Marg

-- ===== Rec/Means =====
section S_Rec_Means

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

/-! ### Sums of the weights -/

lemma bool_sum' (K : ℕ) : ∑ _c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma mat_sum' (q n m : ℕ) [NeZero q] : ∑ _A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) = 1 := by
  have := pmf_sum_toReal (uniformMat q n m)
  simpa only [uniformMat_toReal] using this

lemma vec_sum' (q m : ℕ) [NeZero q] : ∑ _u : Vec q m, (q : ℝ)⁻¹ ^ m = 1 := by
  have := pmf_sum_toReal (iidVec (uniformZq q) m)
  simpa only [iidVec_uniform_toReal] using this

lemma err_sum' (q m : ℕ) [NeZero q] (χ : PMF (ZMod q)) :
    ∑ e : Vec q m, ∏ j, (χ (e j)).toReal = 1 := by
  have := pmf_sum_toReal (iidVec χ m)
  simpa only [iidVec_toReal] using this

lemma err_nonneg {q m : ℕ} (χ : PMF (ZMod q)) (e : Vec q m) : 0 ≤ ∏ j, (χ (e j)).toReal :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

/-! ### The acceptance probability of `D` on a fixed transcript -/

/-- Acceptance probability of one activation of `D` on `(A, b)`. -/
noncomputable def fAcc (q n m : ℕ) (D : RestrictedDec.Adversary) (A : Mat q n m) (b : Vec q m) : ℝ :=
  ∑ dc : Fin (D.p.eval n) → Bool, ((2 : ℝ) ^ (D.p.eval n))⁻¹ *
    (if distBit q n D A b (List.ofFn dc) = true then 1 else 0)

lemma fAcc_nonneg (q n m : ℕ) (D : RestrictedDec.Adversary) (A : Mat q n m) (b : Vec q m) :
    0 ≤ fAcc q n m D A b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)

lemma fAcc_le_one (q n m : ℕ) (D : RestrictedDec.Adversary) (A : Mat q n m) (b : Vec q m) :
    fAcc q n m D A b ≤ 1 := by
  calc fAcc q n m D A b ≤ ∑ _dc : Fin (D.p.eval n) → Bool, ((2 : ℝ) ^ (D.p.eval n))⁻¹ := by
        refine Finset.sum_le_sum fun _ _ => ?_
        exact mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)
    _ = 1 := bool_sum' _

/-- Acceptance probability on LWE samples with secret `s`. -/
noncomputable def pS (q n m : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (s : Vec q n) : ℝ :=
  ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
    fAcc q n m D A (rhs A s e)

/-- Acceptance probability on uniform transcripts. -/
noncomputable def nuU (q n m : ℕ) [NeZero q] (D : RestrictedDec.Adversary) : ℝ :=
  ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * fAcc q n m D A u

lemma activate_headD (D : RestrictedDec.Adversary) (q n m : ℕ) (A : Mat q n m) (b : Vec q m) :
    (((D.activate n [] (BeyondDS.tup [encMat q A, encVec q b])).map
      fun output => output.2.headD false) true).toReal = fAcc q n m D A b := by
  rw [activate_map_toReal]
  rfl

lemma accLWE_eq (q n m : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary) :
    decisionAccept q n m n D ((joint q n m χ).map Prod.snd) =
      ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * pS q n m χ D s := by
  simp only [decisionAccept, joint, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map,
    toReal_bind]
  simp only [Function.comp_apply, activate_headD, iidVec_toReal, uniformZq_toReal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, uniformMat_toReal, pS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma accU_eq' (q n m : ℕ) [NeZero q] (D : RestrictedDec.Adversary) :
    decisionAccept q n m n D (uniformTranscript q n m) = nuU q n m D := by
  simp only [decisionAccept, uniformTranscript, PMF.bind_bind, PMF.bind_map, toReal_bind]
  simp only [Function.comp_apply, activate_headD, iidVec_uniform_toReal, uniformMat_toReal, nuU]

lemma pS_le_one (q n m : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (s : Vec q n) : pS q n m χ D s ≤ 1 := by
  calc pS q n m χ D s ≤ ∑ _A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m,
        (∏ j, (χ (e j)).toReal) * 1 := by
        refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (fAcc_le_one _ _ _ _ _ _)
            (err_nonneg χ e)) (by positivity)
    _ = 1 := by simp only [mul_one, err_sum', mat_sum']

lemma pS_nonneg (q n m : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (s : Vec q n) : 0 ≤ pS q n m χ D s :=
  Finset.sum_nonneg fun A _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun e _ => mul_nonneg (err_nonneg χ e) (fAcc_nonneg _ _ _ _ _ _))

lemma nuU_nonneg (q n m : ℕ) [NeZero q] (D : RestrictedDec.Adversary) : 0 ≤ nuU q n m D :=
  Finset.sum_nonneg fun A _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun u _ => mul_nonneg (by positivity) (fAcc_nonneg _ _ _ _ _ _))

lemma nuU_le_one (q n m : ℕ) [NeZero q] (D : RestrictedDec.Adversary) : nuU q n m D ≤ 1 := by
  calc nuU q n m D ≤ ∑ _A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ _u : Vec q m,
        (q : ℝ)⁻¹ ^ m * 1 := by
        refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (fAcc_le_one _ _ _ _ _ _)
            (by positivity)) (by positivity)
    _ = 1 := by simp only [mul_one, vec_sum', mat_sum']

/-! ### The mean of one run -/

/-- The probability that one run of a test with transformation `tr` accepts, on LWE samples with
secret `s`, with `m·Lb + p(n)` fresh coins. -/
noncomputable def meanT (q n m Lb : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (s : Vec q n) : ℝ :=
  ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
    ∑ c : Fin (m * Lb + D.p.eval n) → Bool, ((2 : ℝ) ^ (m * Lb + D.p.eval n))⁻¹ *
      (if runBit q n m Lb D tr A (rhs A s e) (List.ofFn c) = true then 1 else 0)

lemma coin_split (a b : ℕ) (G : List Bool → ℝ) :
    ∑ c : Fin (a + b) → Bool, ((2 : ℝ) ^ (a + b))⁻¹ * G (List.ofFn c) =
      ∑ σ : Fin a → Bool, ((2 : ℝ) ^ a)⁻¹ * ∑ dc : Fin b → Bool, ((2 : ℝ) ^ b)⁻¹ *
        G (List.ofFn σ ++ List.ofFn dc) := by
  let e : (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun c => (fun i => c (Fin.castAdd b i), fun i => c (Fin.natAdd a i))
      left_inv := fun p => by simp
      right_inv := fun c => Fin.append_castAdd_natAdd }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun dc _ => ?_
  simp only [e, Equiv.coe_fn_mk, List.ofFn_fin_append, pow_add, mul_inv]
  ring

lemma runShift_prefix (q m Lb : ℕ) (σ : Fin (m * Lb) → Bool) (r : List Bool) :
    runShift q m Lb (List.ofFn σ ++ r) = runShift q m Lb (List.ofFn σ) := by
  have h1 := runShift_blockEquiv q m Lb ((blockEquiv m Lb).symm σ) r
  have h2 := runShift_blockEquiv q m Lb ((blockEquiv m Lb).symm σ) []
  rw [Equiv.apply_symm_apply] at h1 h2
  rw [List.append_nil] at h2
  rw [h1, h2]

lemma runBit_split (q n m Lb : ℕ) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (A : Mat q n m) (b : Vec q m)
    (σ : Fin (m * Lb) → Bool) (dc : List Bool) :
    runBit q n m Lb D tr A b (List.ofFn σ ++ dc) =
      distBit q n D (tr (runShift q m Lb (List.ofFn σ)) A b).1
        (tr (runShift q m Lb (List.ofFn σ)) A b).2 dc := by
  simp only [runBit, runShift_prefix]
  rw [List.drop_left' (by simp)]

/-- The mean of a run, with the shift coins separated. -/
lemma meanT_eq (q n m Lb : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (s : Vec q n) :
    meanT q n m Lb χ D tr s =
      ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        ∑ σ : Fin (m * Lb) → Bool, ((2 : ℝ) ^ (m * Lb))⁻¹ *
          fAcc q n m D (tr (runShift q m Lb (List.ofFn σ)) A (rhs A s e)).1
            (tr (runShift q m Lb (List.ofFn σ)) A (rhs A s e)).2 := by
  unfold meanT
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [coin_split (m * Lb) (D.p.eval n)
    (fun l => if runBit q n m Lb D tr A (rhs A s e) l = true then 1 else 0)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  unfold fAcc
  refine Finset.sum_congr rfl fun dc _ => ?_
  rw [runBit_split]

/-- Moving the shift coins outside. -/
lemma swap3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (a : α → ℝ) (b : β → ℝ)
    (c : γ → ℝ) (F : α → β → γ → ℝ) :
    ∑ x, a x * ∑ y, b y * ∑ z, c z * F x y z = ∑ z, c z * ∑ x, a x * ∑ y, b y * F x y z := by
  simp only [Finset.mul_sum]
  calc ∑ x, ∑ y, ∑ z, a x * (b y * (c z * F x y z))
      = ∑ x, ∑ z, ∑ y, a x * (b y * (c z * F x y z)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, a x * (b y * (c z * F x y z)) := Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, c z * (a x * (b y * F x y z)) :=
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => by ring

end CityLWE.Rec

end S_Rec_Means

-- ===== Rec/Means2 =====
section S_Rec_Means2

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

/-- The matrix added by planting: row `i` is `l`. -/
def plantM {q n m : ℕ} (i : Fin n) (l : Vec q m) : Mat q n m :=
  Matrix.of fun i' j => if i' = i then l j else 0

lemma plant_fst {q n m : ℕ} (i : Fin n) (k : ZMod q) (l : Vec q m) (A : Mat q n m) (b : Vec q m) :
    (plant i k l A b).1 = A + plantM i l := by
  ext i' j; simp [plant, plantM]

lemma plant_snd {q n m : ℕ} (i : Fin n) (k : ZMod q) (l : Vec q m) (A : Mat q n m) (b : Vec q m) :
    (plant i k l A b).2 = fun j => b j + l j * k := rfl

lemma rhs_add_plantM {q n m : ℕ} (A : Mat q n m) (s : Vec q n) (e : Vec q m) (i : Fin n)
    (l : Vec q m) : rhs (A + plantM i l) s e = fun j => rhs A s e j + l j * s i := by
  funext j
  simp only [rhs, plantM, Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma plant_sub (q n m : ℕ) [NeZero q] (χ : PMF (ZMod q)) (f : Mat q n m → Vec q m → ℝ)
    (i : Fin n) (l : Vec q m) (k : ZMod q) (s : Vec q n) :
    ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        f (A + plantM i l) (fun j => rhs A s e j + l j * k) =
      ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        f A (fun j => rhs A s e j + l j * (k - s i)) := by
  rw [← Equiv.sum_comp (Equiv.addRight (plantM i l : Mat q n m)) (fun A => (q : ℝ)⁻¹ ^ (n * m) *
    ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) * f A (fun j => rhs A s e j + l j * (k - s i)))]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Equiv.coe_addRight, rhs_add_plantM]
  have : ∀ e : Vec q m, (fun j => rhs A s e j + l j * s i + l j * (k - s i)) =
      (fun j => rhs A s e j + l j * k) := fun e => by funext j; ring
  simp only [this]

lemma mean_plant (q n m Lb : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (i : Fin n) (k : ZMod q) (s : Vec q n) :
    meanT q n m Lb χ D (plant i k) s =
      ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        ∑ σ : Fin (m * Lb) → Bool, ((2 : ℝ) ^ (m * Lb))⁻¹ *
          fAcc q n m D A (fun j => rhs A s e j + runShift q m Lb (List.ofFn σ) j * (k - s i)) := by
  rw [meanT_eq]
  simp only [plant_fst, plant_snd]
  rw [swap3 (fun _ : Mat q n m => (q : ℝ)⁻¹ ^ (n * m)) (fun e : Vec q m => ∏ j, (χ (e j)).toReal)
    (fun _ : Fin (m * Lb) → Bool => ((2 : ℝ) ^ (m * Lb))⁻¹)
    (fun A e σ => fAcc q n m D (A + plantM i (runShift q m Lb (List.ofFn σ)))
      (fun j => rhs A s e j + runShift q m Lb (List.ofFn σ) j * k))]
  rw [swap3 (fun _ : Mat q n m => (q : ℝ)⁻¹ ^ (n * m)) (fun e : Vec q m => ∏ j, (χ (e j)).toReal)
    (fun _ : Fin (m * Lb) → Bool => ((2 : ℝ) ^ (m * Lb))⁻¹)
    (fun A e σ => fAcc q n m D A
      (fun j => rhs A s e j + runShift q m Lb (List.ofFn σ) j * (k - s i)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [plant_sub q n m χ (fAcc q n m D) i (runShift q m Lb (List.ofFn σ)) k s]

lemma mean_correct (q n m Lb : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (i : Fin n) (s : Vec q n) :
    meanT q n m Lb χ D (plant i (s i)) s = pS q n m χ D s := by
  rw [mean_plant]
  simp only [sub_self, mul_zero, add_zero]
  unfold pS
  refine Finset.sum_congr rfl fun A _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  have : (fun j => rhs A s e j) = rhs A s e := rfl
  rw [this, ← Finset.sum_mul, bool_sum', one_mul]

lemma avg_close (q n m : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (s : Vec q n) (H : Mat q n m → Vec q m → ℝ) (ε : ℝ)
    (hH : ∀ A c, |H A c - ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * fAcc q n m D A u| ≤ ε) :
    |∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        H A (rhs A s e) - nuU q n m D| ≤ ε := by
  have hsplit : ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        H A (rhs A s e) - nuU q n m D =
      ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        (H A (rhs A s e) - ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * fAcc q n m D A u) := by
    unfold nuU
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← mul_sub]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, err_sum', one_mul]
  rw [hsplit]
  calc |∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
        (H A (rhs A s e) - ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * fAcc q n m D A u)|
      ≤ ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) * ε := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun A _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_of_nonneg (err_nonneg χ e)]
        exact mul_le_mul_of_nonneg_left (hH _ _) (err_nonneg χ e)
    _ = ε := by rw [← Finset.sum_mul] at *; simp only [← Finset.sum_mul, err_sum', one_mul,
          ← Finset.mul_sum, mat_sum']

lemma shift_avg (q m Lb n : ℕ) (hq : q.Prime) [NeZero q] (D : RestrictedDec.Adversary)
    (A : Mat q n m) (c : Vec q m) (d : ZMod q) (hd : d ≠ 0) :
    |∑ σ : Fin (m * Lb) → Bool, ((2 : ℝ) ^ (m * Lb))⁻¹ *
        fAcc q n m D A (fun j => c j + runShift q m Lb (List.ofFn σ) j * d) -
      ∑ u : Vec q m, (q : ℝ)⁻¹ ^ m * fAcc q n m D A u| ≤ m * q / (2 : ℝ) ^ Lb := by
  have := shift_close q m Lb hq c d hd (fAcc q n m D A) (fun u => fAcc_nonneg _ _ _ _ _ _)
    (fun u => fAcc_le_one _ _ _ _ _ _) (fun _ => [])
  simpa only [List.append_nil] using this

lemma mean_wrong (q n m Lb : ℕ) (hq : q.Prime) [NeZero q] (χ : PMF (ZMod q))
    (D : RestrictedDec.Adversary) (i : Fin n) (k : ZMod q) (s : Vec q n) (hk : k ≠ s i) :
    |meanT q n m Lb χ D (plant i k) s - nuU q n m D| ≤ m * q / (2 : ℝ) ^ Lb := by
  rw [mean_plant]
  exact avg_close q n m χ D s (fun A c => ∑ σ : Fin (m * Lb) → Bool, ((2 : ℝ) ^ (m * Lb))⁻¹ *
      fAcc q n m D A (fun j => c j + runShift q m Lb (List.ofFn σ) j * (k - s i))) _
    (fun A c => shift_avg q m Lb n hq D A c _ (sub_ne_zero.2 hk))

lemma mean_smear (q n m Lb : ℕ) (hq : q.Prime) [NeZero q] (χ : PMF (ZMod q))
    (D : RestrictedDec.Adversary) (s : Vec q n) :
    |meanT q n m Lb χ D smear s - nuU q n m D| ≤ m * q / (2 : ℝ) ^ Lb := by
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  rw [meanT_eq]
  have h := avg_close q n m χ D s (fun A c => ∑ σ : Fin (m * Lb) → Bool, ((2 : ℝ) ^ (m * Lb))⁻¹ *
      fAcc q n m D A (fun j => c j + runShift q m Lb (List.ofFn σ) j * 1)) _
    (fun A c => shift_avg q m Lb n hq D A c 1 one_ne_zero)
  simpa only [mul_one, smear] using h

end CityLWE.Rec

end S_Rec_Means2

-- ===== Rec/Push =====
section S_Rec_Push

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

/-- The data of one run: its sample block, its error block and its coins. -/
abbrev RunSp (q n m R : ℕ) := Mat q n m × Vec q m × (Fin R → Bool)

/-- The law of one run. -/
noncomputable def wR (q n m R : ℕ) (χ : PMF (ZMod q)) (ω : RunSp q n m R) : ℝ :=
  (q : ℝ)⁻¹ ^ (n * m) * ((∏ j, (χ (ω.2.1 j)).toReal) * ((2 : ℝ) ^ R)⁻¹)

lemma wR_nonneg (q n m R : ℕ) (χ : PMF (ZMod q)) (ω : RunSp q n m R) : 0 ≤ wR q n m R χ ω :=
  mul_nonneg (by positivity) (mul_nonneg (err_nonneg χ _) (by positivity))

lemma wR_sum (q n m R : ℕ) [NeZero q] (χ : PMF (ZMod q)) : ∑ ω, wR q n m R χ ω = 1 := by
  calc ∑ ω, wR q n m R χ ω = ∑ _A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ∑ e : Vec q m,
        (∏ j, (χ (e j)).toReal) * ∑ _c : Fin R → Bool, ((2 : ℝ) ^ R)⁻¹ := by
        simp only [wR, Fintype.sum_prod_type, Finset.mul_sum]
    _ = 1 := by simp only [bool_sum', mul_one, err_sum', mat_sum']

/-- The indicator that one run accepts. -/
noncomputable def runX (q n m Lb : ℕ) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (s : Vec q n)
    (ω : RunSp q n m (m * Lb + D.p.eval n)) : ℝ :=
  if runBit q n m Lb D tr ω.1 (rhs ω.1 s ω.2.1) (List.ofFn ω.2.2) = true then 1 else 0

lemma meanT_runSp (q n m Lb : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (s : Vec q n) :
    meanT q n m Lb χ D tr s =
      ∑ ω, wR q n m (m * Lb + D.p.eval n) χ ω * runX q n m Lb D tr s ω := by
  simp only [meanT, wR, runX, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Splitting a tuple of runs into its three coordinates. -/
def runsEquiv (q n m R T : ℕ) :
    (Fin T → RunSp q n m R) ≃ (Fin T → Mat q n m) × ((Fin T → Vec q m) × (Fin T → Fin R → Bool)) where
  toFun y := (fun j => (y j).1, (fun j => (y j).2.1, fun j => (y j).2.2))
  invFun p j := (p.1 j, p.2.1 j, p.2.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Push-forward to independent runs.** -/
lemma push (q n T m R K u : ℕ) [NeZero q] (χ : PMF (ZMod q)) (h : (u + 1) * T * R ≤ K)
    (F : (Fin T → RunSp q n m R) → ℝ) :
    ∑ A : Mat q n (T * m), (q : ℝ)⁻¹ ^ (n * (T * m)) * ∑ e : Vec q (T * m),
        (∏ x, (χ (e x)).toReal) * ∑ c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ *
          F (fun j => (blockA A j, blockB e j, segT u T R K h c j)) =
      ∑ y : Fin T → RunSp q n m R, (∏ j, wR q n m R χ (y j)) * F y := by
  have h1 : ∀ (A : Mat q n (T * m)) (e : Vec q (T * m)),
      ∑ c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ *
          F (fun j => (blockA A j, blockB e j, segT u T R K h c j)) =
        ∑ τ : Fin T → Fin R → Bool, (∏ _j : Fin T, ((2 : ℝ) ^ R)⁻¹) *
          F (fun j => (blockA A j, blockB e j, τ j)) := fun A e =>
    coin_segT u T R K h (fun τ => F (fun j => (blockA A j, blockB e j, τ j)))
  simp only [h1]
  have h2 : ∀ (A : Mat q n (T * m)),
      ∑ e : Vec q (T * m), (∏ x, (χ (e x)).toReal) *
        ∑ τ : Fin T → Fin R → Bool, (∏ _j : Fin T, ((2 : ℝ) ^ R)⁻¹) *
          F (fun j => (blockA A j, blockB e j, τ j)) =
      ∑ E : Fin T → Vec q m, (∏ j, ∏ c, (χ (E j c)).toReal) *
        ∑ τ : Fin T → Fin R → Bool, (∏ _j : Fin T, ((2 : ℝ) ^ R)⁻¹) *
          F (fun j => (blockA A j, E j, τ j)) := fun A =>
    vec_marg q T m (fun x => (χ x).toReal) (fun E => ∑ τ : Fin T → Fin R → Bool,
      (∏ _j : Fin T, ((2 : ℝ) ^ R)⁻¹) * F (fun j => (blockA A j, E j, τ j)))
  simp only [h2]
  rw [mat_marg q n T m (fun B => ∑ E : Fin T → Vec q m, (∏ j, ∏ c, (χ (E j c)).toReal) *
        ∑ τ : Fin T → Fin R → Bool, (∏ _j : Fin T, ((2 : ℝ) ^ R)⁻¹) *
          F (fun j => (B j, E j, τ j)))]
  rw [← (runsEquiv q n m R T).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [runsEquiv, Equiv.coe_fn_symm_mk, wR, Finset.prod_mul_distrib]
  ring

lemma count_eq (q n m T Lb K u : ℕ) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (s : Vec q n)
    (h : (u + 1) * T * (m * Lb + D.p.eval n) ≤ K)
    (A : Mat q n (T * m)) (e : Vec q (T * m)) (c : Fin K → Bool) :
    (testCount q n m T Lb D tr u A (rhs A s e) (List.ofFn c) : ℝ) =
      ∑ j, runX q n m Lb D tr s (blockA A j, blockB e j, segT u T (m * Lb + D.p.eval n) K h c j) := by
  unfold testCount
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [runX, blockB_rhs, ofFn_segT]
  exact if_congr Iff.rfl rfl rfl

/-- **One test is accurate.** -/
lemma bad_le (q n m T Lb K u : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (tr : Vec q m → Mat q n m → Vec q m → Mat q n m × Vec q m) (s : Vec q n)
    (h : (u + 1) * T * (m * Lb + D.p.eval n) ≤ K) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) :
    ∑ A : Mat q n (T * m), (q : ℝ)⁻¹ ^ (n * (T * m)) * ∑ e : Vec q (T * m),
        (∏ x, (χ (e x)).toReal) * ∑ c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ *
          (if (T : ℝ) * δ ≤ |(testCount q n m T Lb D tr u A (rhs A s e) (List.ofFn c) : ℝ) -
              T * meanT q n m Lb χ D tr s| then 1 else 0) ≤ 1 / (4 * T * δ ^ 2) := by
  simp only [count_eq q n m T Lb K u D tr s h]
  rw [push q n T m (m * Lb + D.p.eval n) K u χ h (fun y => if (T : ℝ) * δ ≤
      |∑ j, runX q n m Lb D tr s (y j) - T * meanT q n m Lb χ D tr s| then 1 else 0)]
  rw [meanT_runSp]
  exact cheb (wR q n m _ χ) (wR_nonneg q n m _ χ) (wR_sum q n m _ χ) (runX q n m Lb D tr s)
    (fun ω => by unfold runX; split_ifs <;> norm_num)
    (fun ω => by unfold runX; split_ifs <;> norm_num) T hT δ hδ

end CityLWE.Rec

end S_Rec_Push

-- ===== Rec/Bound =====
section S_Rec_Bound

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

/-! ### The recovery experiment as a sum over secrets -/

/-- The expectation over the samples (with secret `s`) and the coins of the recovery algorithm. -/
noncomputable def Ex (q n m T Ptot : ℕ) [NeZero q] (χ : PMF (ZMod q))
    (F : Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ) : ℝ :=
  ∑ A : Mat q n (T * m), (q : ℝ)⁻¹ ^ (n * (T * m)) * ∑ e : Vec q (T * m),
    (∏ x, (χ (e x)).toReal) * ∑ c : Fin Ptot → Bool, ((2 : ℝ) ^ Ptot)⁻¹ * F A e c

section Ex
variable (q n m T Ptot : ℕ) [NeZero q] (χ : PMF (ZMod q))

lemma Ex_mono (F G : Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ)
    (h : ∀ A e c, F A e c ≤ G A e c) : Ex q n m T Ptot χ F ≤ Ex q n m T Ptot χ G :=
  Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (h A e c) (by positivity)) (err_nonneg χ e)) (by positivity)

lemma Ex_one : Ex q n m T Ptot χ (fun _ _ _ => 1) = 1 := by
  simp only [Ex, mul_one, bool_sum', err_sum', mat_sum']

lemma Ex_sub (F G : Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ) :
    Ex q n m T Ptot χ (fun A e c => F A e c - G A e c) =
      Ex q n m T Ptot χ F - Ex q n m T Ptot χ G := by
  simp only [Ex, mul_sub, Finset.sum_sub_distrib]

lemma Ex_add (F G : Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ) :
    Ex q n m T Ptot χ (fun A e c => F A e c + G A e c) =
      Ex q n m T Ptot χ F + Ex q n m T Ptot χ G := by
  simp only [Ex, mul_add, Finset.sum_add_distrib]

lemma Ex_sum {ι : Type} [Fintype ι]
    (F : ι → Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ) :
    Ex q n m T Ptot χ (fun A e c => ∑ i, F i A e c) = ∑ i, Ex q n m T Ptot χ (F i) := by
  unfold Ex
  simp only [Finset.mul_sum]
  set G : Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ι → ℝ := fun A e c i =>
    (q : ℝ)⁻¹ ^ (n * (T * m)) * ((∏ x, (χ (e x)).toReal) * (((2 : ℝ) ^ Ptot)⁻¹ * F i A e c))
  change ∑ A, ∑ e, ∑ c, ∑ i, G A e c i = ∑ i, ∑ A, ∑ e, ∑ c, G A e c i
  calc ∑ A, ∑ e, ∑ c, ∑ i, G A e c i = ∑ A, ∑ e, ∑ i, ∑ c, G A e c i :=
        Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ A, ∑ i, ∑ e, ∑ c, G A e c i := Finset.sum_congr rfl fun A _ => Finset.sum_comm
    _ = ∑ i, ∑ A, ∑ e, ∑ c, G A e c i := Finset.sum_comm

lemma Ex_nonneg (F : Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ)
    (h : ∀ A e c, 0 ≤ F A e c) : 0 ≤ Ex q n m T Ptot χ F := by
  have := Ex_mono q n m T Ptot χ (fun _ _ _ => 0) F h
  simpa [Ex] using this

end Ex

/-- The success probability of the recovery algorithm for the secret `s`. -/
noncomputable def Succ (q n m T Lb Qs W Ptot : ℕ) [NeZero q] (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (s : Vec q n) : ℝ :=
  Ex q n m T Ptot χ fun A e c =>
    if recoverGuess q n m T Lb Qs W D A (rhs A s e) (List.ofFn c) = s then 1 else 0

lemma recoverProb_eq (q n m T Lb Qs W Ptot : ℕ) [NeZero q] (χ : PMF (ZMod q))
    (D : RestrictedDec.Adversary) :
    recoverProb q n m T Lb Qs W D Ptot χ =
      ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * Succ q n m T Lb Qs W Ptot χ D s := by
  simp only [recoverProb, joint, PMF.bind_bind, PMF.bind_map, toReal_bind]
  simp only [Function.comp_apply, coinLaw_map_toReal, decide_eq_true_eq, iidVec_toReal,
    uniformZq_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, uniformMat_toReal,
    Succ, Ex, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-! ### The deterministic core -/

lemma accept_iff (T W a r : ℕ) :
    T < 4 * W * Int.natAbs ((a : ℤ) - (r : ℤ)) ↔ (T : ℝ) < 4 * W * |(a : ℝ) - r| := by
  have h : ((Int.natAbs ((a : ℤ) - (r : ℤ)) : ℕ) : ℝ) = |(a : ℝ) - r| := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
  rw [← h]
  norm_cast

lemma find_eq (q : ℕ) (P : ℕ → Bool) (k0 : ℕ) (hk0 : k0 < q) (h1 : P k0 = true)
    (h2 : ∀ j < k0, P j = false) : (List.range q).find? P = some k0 := by
  rw [List.find?_range_eq_some]
  refine ⟨h1, List.mem_range.2 hk0, fun j hj => ?_⟩
  simp [h2 j hj]

lemma guess_eq (q n m T Lb Qs W : ℕ) [NeZero q] (D : RestrictedDec.Adversary)
    (A : Mat q n (T * m)) (b : Vec q (T * m)) (c : List Bool) (s : Vec q n)
    (μ : Fin n → ℕ → ℝ) (μr p ν x : ℝ) (hT : 0 < T) (hW : 1 ≤ W)
    (hx : 16 * (W : ℝ) * x = 1)
    (hgood : ∀ (i : Fin n) (k : ℕ), k < q →
      |(testCount q n m T Lb D (plant i (k : ZMod q)) ((i : ℕ) * Qs + k) A b c : ℝ) - T * μ i k|
        < T * x)
    (hgr : |(testCount q n m T Lb D smear (n * Qs) A b c : ℝ) - T * μr| < T * x)
    (hμr : |μr - ν| ≤ x)
    (hwrong : ∀ (i : Fin n) (k : ℕ), k < q → (k : ZMod q) ≠ s i → |μ i k - ν| ≤ x)
    (hright : ∀ i, μ i (s i).val = p)
    (hp : 8 * x ≤ |p - ν|) :
    recoverGuess q n m T Lb Qs W D A b c = s := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hxpos : 0 < x := by
    by_contra hneg; rw [not_lt] at hneg; nlinarith
  funext i
  unfold recoverGuess
  rw [find_eq q _ (s i).val (ZMod.val_lt _) ?_ ?_]
  · simp only [Option.getD_some, ZMod.natCast_zmod_val]
  · -- the correct guess is accepted
    rw [decide_eq_true_eq, accept_iff]
    set a : ℝ := (testCount q n m T Lb D (plant i (((s i).val : ℕ) : ZMod q))
      ((i : ℕ) * Qs + (s i).val) A b c : ℝ)
    set r : ℝ := (testCount q n m T Lb D smear (n * Qs) A b c : ℝ)
    have ha := hgood i (s i).val (ZMod.val_lt _)
    rw [hright i] at ha
    have ha' := abs_lt.1 ha
    have hr' := abs_lt.1 hgr
    have hμ' := abs_le.1 hμr
    have key : 5 * T * x < |a - r| := by
      rcases le_abs'.1 hp with h | h
      · have h1 : T * p - T * ν ≤ T * (-(8 * x)) := by nlinarith
        have h2 : T * ν - T * μr ≤ T * x := by nlinarith
        have : r - a > 5 * T * x := by nlinarith
        rw [abs_sub_comm]; exact lt_of_lt_of_le this (le_abs_self _)
      · have h1 : T * p - T * ν ≥ T * (8 * x) := by nlinarith
        have h2 : T * μr - T * ν ≤ T * x := by nlinarith
        have : a - r > 5 * T * x := by nlinarith
        exact lt_of_lt_of_le this (le_abs_self _)
    have : 4 * (W : ℝ) * (5 * T * x) = 5 * T / 4 := by
      have : 4 * (W : ℝ) * (5 * T * x) = 5 * T * (16 * W * x) / 4 := by ring
      rw [this, hx]; ring
    calc (T : ℝ) < 5 * T / 4 := by linarith
      _ = 4 * W * (5 * T * x) := this.symm
      _ ≤ 4 * W * |a - r| := by
        apply mul_le_mul_of_nonneg_left key.le; positivity
  · -- smaller guesses are rejected
    intro j hj
    have hjq : j < q := lt_trans hj (ZMod.val_lt _)
    have hne : (j : ZMod q) ≠ s i := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjq] at this
      omega
    rw [decide_eq_false_iff_not, accept_iff, not_lt]
    set a : ℝ := (testCount q n m T Lb D (plant i (j : ZMod q)) ((i : ℕ) * Qs + j) A b c : ℝ)
    set r : ℝ := (testCount q n m T Lb D smear (n * Qs) A b c : ℝ)
    have ha' := abs_lt.1 (hgood i j hjq)
    have hr' := abs_lt.1 hgr
    have hμ' := abs_le.1 hμr
    have hw' := abs_le.1 (hwrong i j hjq hne)
    have h1 : T * μ i j - T * μr ≤ T * (2 * x) := by nlinarith
    have h2 : T * μr - T * μ i j ≤ T * (2 * x) := by nlinarith
    have key : |a - r| < 4 * T * x := by
      rw [abs_lt]; constructor <;> nlinarith
    have : 4 * (W : ℝ) * (4 * T * x) = T := by
      have : 4 * (W : ℝ) * (4 * T * x) = T * (16 * W * x) := by ring
      rw [this, hx, mul_one]
    calc 4 * (W : ℝ) * |a - r| ≤ 4 * W * (4 * T * x) := by
          apply mul_le_mul_of_nonneg_left key.le; positivity
      _ = T := this

end CityLWE.Rec

end S_Rec_Bound

-- ===== Rec/Main =====
section S_Rec_Main

set_option autoImplicit false
open Finset PPSLattice

namespace CityLWE.Rec
open CityLWE CityLWE.Agree

lemma ind01 (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1 := by
  split_ifs <;> simp

lemma ind_nonneg (P : Prop) [Decidable P] : 0 ≤ (if P then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

theorem recovery_bound_main (q n m T Lb Qs W Ptot : ℕ) (hq : q.Prime) (hQs : q ≤ Qs) (hW : 1 ≤ W)
    (hLb : 16 * W * m * q ≤ 2 ^ Lb) (hT : 128 * (n * q + 1) * W ^ 2 ≤ T)
    (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (hP : (n * Qs + 1) * T * (m * Lb + D.p.eval n) ≤ Ptot)
    (hadv : 1 / (W : ℝ) ≤ decisionAdvantage q n m n χ D) :
    1 / (4 * (W : ℝ)) ≤ recoverProb q n m T Lb Qs W D Ptot χ := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hWpos : (0 : ℝ) < W := by linarith
  set x : ℝ := 1 / (16 * W) with hxdef
  have hx : 16 * (W : ℝ) * x = 1 := by rw [hxdef]; field_simp
  have hxpos : 0 < x := by rw [hxdef]; positivity
  have hTpos : 0 < T := by
    have : 0 < 128 * (n * q + 1) * W ^ 2 := by positivity
    omega
  have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hT' : 128 * ((n : ℝ) * q + 1) * (W : ℝ) ^ 2 ≤ T := by exact_mod_cast hT
  set ν := nuU q n m D with hν
  -- the shift error is at most `x`
  have hε : (m : ℝ) * q / 2 ^ Lb ≤ x := by
    have h2 : (0 : ℝ) < 2 ^ Lb := by positivity
    have hL : 16 * (W : ℝ) * m * q ≤ 2 ^ Lb := by exact_mod_cast hLb
    rw [div_le_iff₀ h2]
    have : 16 * (W : ℝ) * (m * q) ≤ 16 * W * (x * 2 ^ Lb) := by
      rw [show 16 * (W : ℝ) * (x * 2 ^ Lb) = (16 * W * x) * 2 ^ Lb by ring, hx, one_mul]
      linarith
    exact le_of_mul_le_mul_left this (by positivity)
  -- the error bound of one test
  have hB : ((n : ℝ) * q + 1) * (1 / (4 * T * x ^ 2)) ≤ 1 / 2 := by
    have e1 : 1 / (4 * (T : ℝ) * x ^ 2) = 64 * W ^ 2 / T := by
      rw [hxdef]; field_simp; ring
    rw [e1, ← mul_div_assoc, div_le_iff₀ hTr]
    nlinarith [hT']
  -- success for a good secret
  have hsucc : ∀ s : Vec q n, 8 * x ≤ |pS q n m χ D s - ν| →
      1 / 2 ≤ Succ q n m T Lb Qs W Ptot χ D s := by
    intro s hs
    let bad : Fin n → Fin q → Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ :=
      fun i k A e c => if (T : ℝ) * x ≤
        |(testCount q n m T Lb D (plant i ((k : ℕ) : ZMod q)) ((i : ℕ) * Qs + k) A (rhs A s e)
            (List.ofFn c) : ℝ) - T * meanT q n m Lb χ D (plant i ((k : ℕ) : ZMod q)) s|
        then 1 else 0
    let badr : Mat q n (T * m) → Vec q (T * m) → (Fin Ptot → Bool) → ℝ :=
      fun A e c => if (T : ℝ) * x ≤
        |(testCount q n m T Lb D smear (n * Qs) A (rhs A s e) (List.ofFn c) : ℝ) -
          T * meanT q n m Lb χ D smear s| then 1 else 0
    have hbad0 : ∀ i k A e c, 0 ≤ bad i k A e c := fun i k A e c => ind_nonneg _
    have hpt : ∀ A e c, 1 - ((∑ i, ∑ k, bad i k A e c) + badr A e c) ≤
        (if recoverGuess q n m T Lb Qs W D A (rhs A s e) (List.ofFn c) = s then 1 else 0) := by
      intro A e c
      by_cases hall : (∀ i k, bad i k A e c = 0) ∧ badr A e c = 0
      · have hg : recoverGuess q n m T Lb Qs W D A (rhs A s e) (List.ofFn c) = s := by
          refine guess_eq q n m T Lb Qs W D A (rhs A s e) (List.ofFn c) s
            (fun i k => meanT q n m Lb χ D (plant i (k : ZMod q)) s)
            (meanT q n m Lb χ D smear s) (pS q n m χ D s) ν x hTpos hW hx ?_ ?_ ?_ ?_ ?_ hs
          · intro i k hk
            have h0 := hall.1 i ⟨k, hk⟩
            simp only [bad] at h0
            split_ifs at h0 with h'
            · norm_num at h0
            · exact lt_of_not_ge h'
          · have h0 := hall.2
            simp only [badr] at h0
            split_ifs at h0 with h'
            · norm_num at h0
            · exact lt_of_not_ge h'
          · exact (mean_smear q n m Lb hq χ D s).trans hε
          · intro i k _ hne
            exact (mean_wrong q n m Lb hq χ D i (k : ZMod q) s hne).trans hε
          · intro i
            simp only [ZMod.natCast_zmod_val]
            exact mean_correct q n m Lb χ D i s
        rw [if_pos hg]
        have : ∑ i, ∑ k, bad i k A e c = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => hall.1 i k
        rw [this, hall.2]; norm_num
      · have h1 : 1 ≤ (∑ i, ∑ k, bad i k A e c) + badr A e c := by
          rw [not_and_or] at hall
          rcases hall with h | h
          · push Not at h
            obtain ⟨i, k, hik⟩ := h
            have hik1 : bad i k A e c = 1 := (ind01 _).resolve_left hik
            have := Finset.single_le_sum (f := fun k => bad i k A e c) (fun k _ => hbad0 i k A e c)
              (Finset.mem_univ k)
            have := Finset.single_le_sum (f := fun i => ∑ k, bad i k A e c)
              (fun i _ => Finset.sum_nonneg fun k _ => hbad0 i k A e c) (Finset.mem_univ i)
            have : 0 ≤ badr A e c := ind_nonneg _
            linarith
          · have hr1 : badr A e c = 1 := (ind01 _).resolve_left h
            have : 0 ≤ ∑ i, ∑ k, bad i k A e c :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hbad0 i k A e c
            linarith
        have : 0 ≤ (if recoverGuess q n m T Lb Qs W D A (rhs A s e) (List.ofFn c) = s
            then (1 : ℝ) else 0) := ind_nonneg _
        linarith
    have hPb : ∀ i k, Ex q n m T Ptot χ (bad i k) ≤ 1 / (4 * T * x ^ 2) := by
      intro i k
      have hu : ((i : ℕ) * Qs + k + 1) * T * (m * Lb + D.p.eval n) ≤ Ptot := by
        refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)) hP
        have hi := i.isLt
        have hk := k.isLt
        have : ((i : ℕ) + 1) * Qs ≤ n * Qs := Nat.mul_le_mul_right _ hi
        nlinarith
      exact bad_le q n m T Lb Ptot ((i : ℕ) * Qs + k) χ D (plant i ((k : ℕ) : ZMod q)) s hu
        hTpos x hxpos
    have hPr : Ex q n m T Ptot χ badr ≤ 1 / (4 * T * x ^ 2) :=
      bad_le q n m T Lb Ptot (n * Qs) χ D smear s hP hTpos x hxpos
    have hlin : Ex q n m T Ptot χ (fun A e c => 1 - ((∑ i, ∑ k, bad i k A e c) + badr A e c)) =
        1 - ((∑ i, ∑ k, Ex q n m T Ptot χ (bad i k)) + Ex q n m T Ptot χ badr) := by
      rw [Ex_sub q n m T Ptot χ (fun _ _ _ => 1)
        (fun A e c => (∑ i, ∑ k, bad i k A e c) + badr A e c), Ex_one,
        Ex_add q n m T Ptot χ (fun A e c => ∑ i, ∑ k, bad i k A e c) badr,
        Ex_sum q n m T Ptot χ (fun i A e c => ∑ k, bad i k A e c)]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Ex_sum q n m T Ptot χ (fun k A e c => bad i k A e c)
    have hmono := Ex_mono q n m T Ptot χ _ _ hpt
    rw [hlin] at hmono
    have hsum : (∑ i : Fin n, ∑ k : Fin q, Ex q n m T Ptot χ (bad i k)) ≤
        (n : ℝ) * q * (1 / (4 * T * x ^ 2)) := by
      calc (∑ i : Fin n, ∑ k : Fin q, Ex q n m T Ptot χ (bad i k))
          ≤ ∑ _i : Fin n, ∑ _k : Fin q, 1 / (4 * (T : ℝ) * x ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hPb i k
        _ = (n : ℝ) * q * (1 / (4 * T * x ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have : Succ q n m T Lb Qs W Ptot χ D s =
        Ex q n m T Ptot χ (fun A e c =>
          if recoverGuess q n m T Lb Qs W D A (rhs A s e) (List.ofFn c) = s then 1 else 0) := rfl
    rw [this]
    nlinarith
  -- most secrets are good
  have hadv' : 1 / (W : ℝ) ≤ |∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * pS q n m χ D s - ν| := by
    rw [decisionAdvantage, accLWE_eq, accU_eq'] at hadv; exact hadv
  have hsplit : ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * pS q n m χ D s - ν =
      ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * (pS q n m χ D s - ν) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, vec_sum', one_mul]
  have hgood : 8 * x ≤ ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n *
      (if 8 * x ≤ |pS q n m χ D s - ν| then 1 else 0) := by
    have h1 : |∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * pS q n m χ D s - ν| ≤
        ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * ((if 8 * x ≤ |pS q n m χ D s - ν| then 1 else 0) + 8 * x) := by
      rw [hsplit]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs with h
      · have := pS_le_one q n m χ D s
        have := pS_nonneg q n m χ D s
        have := nuU_le_one q n m D
        have := nuU_nonneg q n m D
        rw [abs_le]; constructor <;> linarith
      · linarith [not_le.1 h]
    have h2 : ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * ((if 8 * x ≤ |pS q n m χ D s - ν| then 1 else 0) + 8 * x) =
        ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * (if 8 * x ≤ |pS q n m χ D s - ν| then 1 else 0) + 8 * x := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, vec_sum', one_mul]
    have h3 : 1 / (W : ℝ) = 16 * x := by rw [hxdef]; field_simp
    linarith
  -- assemble
  rw [recoverProb_eq]
  have h4 : ∀ s : Vec q n, (q : ℝ)⁻¹ ^ n * ((if 8 * x ≤ |pS q n m χ D s - ν| then 1 else 0) / 2) ≤
      (q : ℝ)⁻¹ ^ n * Succ q n m T Lb Qs W Ptot χ D s := by
    intro s
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h
    · linarith [hsucc s h]
    · have : 0 ≤ Succ q n m T Lb Qs W Ptot χ D s :=
        Ex_nonneg q n m T Ptot χ _ fun A e c => ind_nonneg _
      linarith
  have h5 := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Vec q n))) => h4 s
  have h6 : ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * ((if 8 * x ≤ |pS q n m χ D s - ν| then 1 else 0) / 2) =
      (∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * (if 8 * x ≤ |pS q n m χ D s - ν| then 1 else 0)) / 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ => by ring
  have h7 : 1 / (4 * (W : ℝ)) = 4 * x := by rw [hxdef]; field_simp; ring
  rw [h6] at h5
  linarith

end CityLWE.Rec

end S_Rec_Main

open QAlgorithms.Complexity PPSLattice CityLWE

theorem solution (q n m T Lb Qs W Ptot : ℕ) (hq : q.Prime) (hQs : q ≤ Qs) (hW : 1 ≤ W)
    (hLb : 16 * W * m * q ≤ 2 ^ Lb) (hT : 128 * (n * q + 1) * W ^ 2 ≤ T)
    (χ : PMF (ZMod q)) (D : RestrictedDec.Adversary)
    (hP : (n * Qs + 1) * T * (m * Lb + D.p.eval n) ≤ Ptot)
    (hadv : 1 / (W : ℝ) ≤ decisionAdvantage q n m n χ D) :
    1 / (4 * (W : ℝ)) ≤ recoverProb q n m T Lb Qs W D Ptot χ :=
  CityLWE.Rec.recovery_bound_main q n m T Lb Qs W Ptot hq hQs hW hLb hT χ D hP hadv
