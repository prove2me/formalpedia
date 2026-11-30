-- Prove2me | solution 1 for CityLWE.agreement_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:17:01.006717+00:00
-- url     : https://prove2.me/submissions/e6e3bf33-cdd1-4215-80ad-a4f4c20563c3

import Mathlib
import Definitions.hex_ff.hex_05.Def_CityLWE_AgreementTest

-- ===== Basic =====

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

-- ===== Core =====

set_option autoImplicit false
open Finset

namespace CityLWE.Agree

/-- For a probability vector `F` on a set of size `N ≥ 2` and a point `s`,
`∑ F x ^ 2 ≥ 1/N + N/(N-1) (F s - 1/N)^2`. -/
lemma sum_sq_ge {V : Type} [Fintype V] [DecidableEq V] (F : V → ℝ)
    (h1 : ∑ x, F x = 1) (s : V) (hN : 2 ≤ Fintype.card V) :
    1 / (Fintype.card V : ℝ) + (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) *
      (F s - 1 / (Fintype.card V : ℝ)) ^ 2 ≤ ∑ x, F x ^ 2 := by
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hsplit : ∀ g : V → ℝ, ∑ x, g x = g s + ∑ x ∈ univ.erase s, g x := fun g => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have hcard : ((univ.erase s).card : ℝ) = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Nat.cast_sub (by omega)]
    simp [hNdef]
  have hrest : ∑ x ∈ univ.erase s, F x = 1 - F s := by
    have := hsplit F; linarith
  have hcs : (∑ x ∈ univ.erase s, F x) ^ 2 ≤ (N - 1) * ∑ x ∈ univ.erase s, F x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ.erase s) (f := F)
    rwa [hcard] at this
  rw [hrest] at hcs
  have hq : (1 - F s) ^ 2 / (N - 1) ≤ ∑ x ∈ univ.erase s, F x ^ 2 := by
    rw [div_le_iff₀ hN1]; linarith
  have hid : 1 / N + N / (N - 1) * (F s - 1 / N) ^ 2 = F s ^ 2 + (1 - F s) ^ 2 / (N - 1) := by
    field_simp
    ring
  rw [hid, hsplit (fun x => F x ^ 2)]
  linarith

/-- **Collision lower bound.** Let `μ` be a probability weight on `Ω`, `G : V → Ω → V`, and
`N = |V| ≥ 2`. With `p' = (1/N) ∑_s Pr_ω[G s ω = s]`, the probability that two independent
draws agree, averaged over a uniform `s`, is at least `1/N + N/(N-1) (p' - 1/N)^2`. -/
lemma collision_lower {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] (μ : Ω → ℝ)
    (hμ1 : ∑ ω, μ ω = 1) (G : V → Ω → V) (hN : 2 ≤ Fintype.card V) :
    1 / (Fintype.card V : ℝ) + (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) *
      ((1 / (Fintype.card V : ℝ)) * (∑ s, ∑ ω, μ ω * (if G s ω = s then 1 else 0)) -
        1 / (Fintype.card V : ℝ)) ^ 2 ≤
    (1 / (Fintype.card V : ℝ)) *
      ∑ s, ∑ ω₁, ∑ ω₂, μ ω₁ * μ ω₂ * (if G s ω₁ = G s ω₂ then 1 else 0) := by
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  set F : V → V → ℝ := fun s x => ∑ ω, μ ω * (if G s ω = x then 1 else 0) with hF
  have hF1 : ∀ s, ∑ x, F s x = 1 := fun s => by
    simp only [hF]
    rw [Finset.sum_comm]
    simp [hμ1]
  have hpair : ∀ s, ∑ ω₁, ∑ ω₂, μ ω₁ * μ ω₂ * (if G s ω₁ = G s ω₂ then 1 else 0) =
      ∑ x, F s x ^ 2 := fun s => by
    symm
    calc ∑ x, F s x ^ 2 = ∑ x, ∑ ω₁, ∑ ω₂, (μ ω₁ * (if G s ω₁ = x then 1 else 0)) *
          (μ ω₂ * (if G s ω₂ = x then 1 else 0)) := by
          simp only [hF, sq, Finset.sum_mul_sum]
      _ = ∑ ω₁, ∑ x, ∑ ω₂, (μ ω₁ * (if G s ω₁ = x then 1 else 0)) *
          (μ ω₂ * (if G s ω₂ = x then 1 else 0)) := Finset.sum_comm
      _ = ∑ ω₁, ∑ ω₂, ∑ x, (μ ω₁ * (if G s ω₁ = x then 1 else 0)) *
          (μ ω₂ * (if G s ω₂ = x then 1 else 0)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
          rw [Finset.sum_eq_single (G s ω₁)]
          · by_cases h : G s ω₁ = G s ω₂
            · simp [h]
            · simp [h, Ne.symm h]
          · intro x _ hx
            simp [Ne.symm hx]
          · simp
  simp_rw [hpair]
  have hdiag : ∀ s, ∑ ω, μ ω * (if G s ω = s then 1 else 0) = F s s := fun s => rfl
  simp_rw [hdiag]
  -- pointwise bound and averaging
  have hpt := fun s => sum_sq_ge (F s) (hF1 s) s hN
  have hsum : ∑ s, (1 / N + N / (N - 1) * (F s s - 1 / N) ^ 2) ≤ ∑ s, ∑ x, F s x ^ 2 :=
    Finset.sum_le_sum fun s _ => hpt s
  have hjensen : (∑ s, (F s s - 1 / N)) ^ 2 ≤ N * ∑ s, (F s s - 1 / N) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun s => F s s - 1 / N)
    simpa [hNdef] using this
  have hmean : (1 / N) * (∑ s, F s s) - 1 / N = (1 / N) * ∑ s, (F s s - 1 / N) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hNdef]
    field_simp
  rw [hmean]
  have hc : 0 ≤ N / (N - 1) := div_nonneg hNpos.le hN1.le
  have hconst : ∑ s : V, (1 / N + N / (N - 1) * (F s s - 1 / N) ^ 2) =
      1 + N / (N - 1) * ∑ s, (F s s - 1 / N) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hNdef]; field_simp
  rw [hconst] at hsum
  have key : (1 / N * ∑ s, (F s s - 1 / N)) ^ 2 ≤ (1 / N) * ∑ s, (F s s - 1 / N) ^ 2 := by
    rw [mul_pow]
    have : (1 / N) ^ 2 * (∑ s, (F s s - 1 / N)) ^ 2 ≤ (1 / N) ^ 2 * (N * ∑ s, (F s s - 1 / N) ^ 2) :=
      mul_le_mul_of_nonneg_left hjensen (by positivity)
    calc _ ≤ (1 / N) ^ 2 * (N * ∑ s, (F s s - 1 / N) ^ 2) := this
      _ = (1 / N) * ∑ s, (F s s - 1 / N) ^ 2 := by field_simp
  calc 1 / N + N / (N - 1) * (1 / N * ∑ s, (F s s - 1 / N)) ^ 2
      ≤ 1 / N + N / (N - 1) * ((1 / N) * ∑ s, (F s s - 1 / N) ^ 2) := by gcongr
    _ = (1 / N) * (1 + N / (N - 1) * ∑ s, (F s s - 1 / N) ^ 2) := by field_simp
    _ ≤ (1 / N) * ∑ s, ∑ x, F s x ^ 2 := by gcongr

end CityLWE.Agree

-- ===== Mask =====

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

-- ===== Upper =====

set_option autoImplicit false
open Finset

namespace CityLWE.Agree

/-- **Collision upper bound.** If the guesses are `g (σ x y) - r x` with `σ x` a weight-preserving
bijection of `Y`, the probability that two independent runs agree is at most the largest point
mass `δ` of the mask `r`. -/
lemma collision_upper {V X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup V] [DecidableEq V]
    (α : X → ℝ) (β : Y → ℝ) (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y)
    (hα1 : ∑ x, α x = 1) (hβ1 : ∑ y, β y = 1)
    (r : X → V) (g : Y → V) (σ : X → Y ≃ Y) (hσ : ∀ x y, β (σ x y) = β y)
    (H : X → Y → V) (hH : ∀ x y, H x y = g (σ x y) - r x)
    (δ : ℝ) (hmass : ∀ v, ∑ x, α x * (if r x = v then 1 else 0) ≤ δ) :
    ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, α x₁ * β y₁ * (α x₂ * β y₂) *
      (if H x₁ y₁ = H x₂ y₂ then 1 else 0) ≤ δ := by
  -- remove the bijections
  have hsub : ∀ (x : X) (Φ : V → ℝ), ∑ y, β y * Φ (H x y) = ∑ y, β y * Φ (g y - r x) := by
    intro x Φ
    refine Fintype.sum_equiv (σ x) _ _ fun y => ?_
    rw [hH, hσ]
  have step1 : ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, α x₁ * β y₁ * (α x₂ * β y₂) *
      (if H x₁ y₁ = H x₂ y₂ then 1 else 0) =
      ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, α x₁ * β y₁ * (α x₂ * β y₂) *
      (if g y₁ - r x₁ = g y₂ - r x₂ then 1 else 0) := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    have e1 := hsub x₁ (fun v => ∑ x₂, ∑ y₂, α x₁ * (α x₂ * β y₂) *
      (if v = H x₂ y₂ then 1 else 0))
    calc ∑ y₁, ∑ x₂, ∑ y₂, α x₁ * β y₁ * (α x₂ * β y₂) * (if H x₁ y₁ = H x₂ y₂ then 1 else 0)
        = ∑ y₁, β y₁ * (∑ x₂, ∑ y₂, α x₁ * (α x₂ * β y₂) *
            (if H x₁ y₁ = H x₂ y₂ then 1 else 0)) := by
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          ring
      _ = ∑ y₁, β y₁ * (∑ x₂, ∑ y₂, α x₁ * (α x₂ * β y₂) *
            (if g y₁ - r x₁ = H x₂ y₂ then 1 else 0)) := e1
      _ = ∑ y₁, ∑ x₂, ∑ y₂, α x₁ * β y₁ * (α x₂ * β y₂) *
            (if g y₁ - r x₁ = g y₂ - r x₂ then 1 else 0) := by
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          have e2 := hsub x₂ (fun v => α x₁ * α x₂ * β y₁ * (if g y₁ - r x₁ = v then 1 else 0))
          calc β y₁ * ∑ y₂, α x₁ * (α x₂ * β y₂) * (if g y₁ - r x₁ = H x₂ y₂ then 1 else 0)
              = ∑ y₂, β y₂ * (α x₁ * α x₂ * β y₁ * (if g y₁ - r x₁ = H x₂ y₂ then 1 else 0)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y₂ _ => ?_
                ring
            _ = ∑ y₂, β y₂ * (α x₁ * α x₂ * β y₁ *
                  (if g y₁ - r x₁ = g y₂ - r x₂ then 1 else 0)) := e2
            _ = _ := by
                refine Finset.sum_congr rfl fun y₂ _ => ?_
                ring
  rw [step1]
  -- bound the innermost mask sum
  have inner : ∀ x₁ y₁ y₂, ∑ x₂, α x₂ * (if g y₁ - r x₁ = g y₂ - r x₂ then 1 else 0) ≤ δ := by
    intro x₁ y₁ y₂
    calc ∑ x₂, α x₂ * (if g y₁ - r x₁ = g y₂ - r x₂ then 1 else 0)
        = ∑ x₂, α x₂ * (if r x₂ = g y₂ - g y₁ + r x₁ then 1 else 0) := by
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          congr 1
          have : (g y₁ - r x₁ = g y₂ - r x₂) ↔ (r x₂ = g y₂ - g y₁ + r x₁) := by
            constructor <;> intro h
            · rw [show r x₂ = g y₂ - (g y₂ - r x₂) by abel, ← h]; abel
            · rw [h]; abel
          simp only [this]
      _ ≤ δ := hmass _
  calc ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, α x₁ * β y₁ * (α x₂ * β y₂) *
        (if g y₁ - r x₁ = g y₂ - r x₂ then 1 else 0)
      = ∑ x₁, ∑ y₁, α x₁ * β y₁ * ∑ y₂, β y₂ *
          ∑ x₂, α x₂ * (if g y₁ - r x₁ = g y₂ - r x₂ then 1 else 0) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        ring
    _ ≤ ∑ x₁, ∑ y₁, α x₁ * β y₁ * ∑ y₂, β y₂ * δ := by
        refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun y₁ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hα x₁) (hβ y₁))
        exact Finset.sum_le_sum fun y₂ _ => mul_le_mul_of_nonneg_left (inner x₁ y₁ y₂) (hβ y₂)
    _ = δ := by
        have hb : ∑ y₂, β y₂ * δ = δ := by rw [← Finset.sum_mul, hβ1, one_mul]
        simp_rw [hb, ← Finset.sum_mul, ← Finset.mul_sum, hβ1, mul_one, hα1, one_mul]

end CityLWE.Agree

-- ===== Struct =====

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

-- ===== Struct2 =====

set_option autoImplicit false
open Finset QAlgorithms.Complexity PPSLattice

namespace CityLWE.Agree

/-- Per-block randomness other than the mask: matrix, error or label vector, solver coins. -/
abbrev Yb (q n m P : ℕ) := Mat q n m × Vec q m × (Fin P → Bool)
/-- Per-block randomness: mask coins, then the rest. -/
abbrev Om (q n m P L : ℕ) := (Fin L → Bool) × Yb q n m P

/-- Splitting the randomness of the `2m`-sample experiment into the two blocks. -/
def Ψ (q n m P L : ℕ) : Om q n m P L × Om q n m P L ≃
    Mat q n (m + m) × Vec q (m + m) × (Fin (2 * P + 2 * L) → Bool) :=
  (show Om q n m P L × Om q n m P L ≃ (Mat q n m × Mat q n m) × ((Vec q m × Vec q m) ×
      (((Fin P → Bool) × (Fin P → Bool)) × ((Fin L → Bool) × (Fin L → Bool)))) from
    { toFun := fun p => ((p.1.2.1, p.2.2.1), ((p.1.2.2.1, p.2.2.2.1),
        ((p.1.2.2.2, p.2.2.2.2), (p.1.1, p.2.1))))
      invFun := fun x => ((x.2.2.2.1, (x.1.1, x.2.1.1, x.2.2.1.1)),
        (x.2.2.2.2, (x.1.2, x.2.1.2, x.2.2.1.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    (Equiv.prodCongr (matJoin q n m) (Equiv.prodCongr (Fin.appendEquiv m m) (coinEquiv P L)))

lemma Ψ_apply (q n m P L : ℕ) (p : Om q n m P L × Om q n m P L) :
    Ψ q n m P L p = (matJoin q n m (p.1.2.1, p.2.2.1),
      Fin.append p.1.2.2.1 p.2.2.2.1, coinEquiv P L ((p.1.2.2.2, p.2.2.2.2), (p.1.1, p.2.1))) := rfl

lemma colL_join (q n m : ℕ) (A₁ A₂ : Mat q n m) : colL (matJoin q n m (A₁, A₂)) = A₁ := by
  ext i j; simp only [colL, matJoin, Equiv.coe_fn_mk, Matrix.of_apply, Fin.append_left]

lemma colR_join (q n m : ℕ) (A₁ A₂ : Mat q n m) : colR (matJoin q n m (A₁, A₂)) = A₂ := by
  ext i j; simp only [colR, matJoin, Equiv.coe_fn_mk, Matrix.of_apply, Fin.append_right]

lemma vecL_rhs (q n m : ℕ) (A₁ A₂ : Mat q n m) (s : Vec q n) (e₁ e₂ : Vec q m) :
    vecL (rhs (matJoin q n m (A₁, A₂)) s (Fin.append e₁ e₂)) = rhs A₁ s e₁ := by
  funext j; simp only [vecL, rhs, matJoin, Equiv.coe_fn_mk, Matrix.of_apply, Fin.append_left]

lemma vecR_rhs (q n m : ℕ) (A₁ A₂ : Mat q n m) (s : Vec q n) (e₁ e₂ : Vec q m) :
    vecR (rhs (matJoin q n m (A₁, A₂)) s (Fin.append e₁ e₂)) = rhs A₂ s e₂ := by
  funext j; simp only [vecR, rhs, matJoin, Equiv.coe_fn_mk, Matrix.of_apply, Fin.append_right]

lemma vecL_append (q m : ℕ) (u₁ u₂ : Vec q m) : vecL (Fin.append u₁ u₂) = u₁ := by
  funext j; simp only [vecL, Fin.append_left]

lemma vecR_append (q m : ℕ) (u₁ u₂ : Vec q m) : vecR (Fin.append u₁ u₂) = u₂ := by
  funext j; simp only [vecR, Fin.append_right]

lemma agreeBit_Ψ (q n m P L : ℕ) (Sf : Str → Str) (A₁ A₂ : Mat q n m) (b₁ b₂ : Vec q m)
    (c₁ c₂ : Fin P → Bool) (R₁ R₂ : Fin L → Bool) (A : Mat q n (m + m)) (b : Vec q (m + m))
    (hA₁ : colL A = A₁) (hA₂ : colR A = A₂) (hb₁ : vecL b = b₁) (hb₂ : vecR b = b₂) :
    agreeBit q n m P L Sf A b (List.ofFn (coinEquiv P L ((c₁, c₂), (R₁, R₂)))) =
      decide (maskedGuess q n m P Sf A₁ b₁ (maskOf q n (List.ofFn R₁)) (List.ofFn c₁) =
        maskedGuess q n m P Sf A₂ b₂ (maskOf q n (List.ofFn R₂)) (List.ofFn c₂)) := by
  rw [agreeBit, coinEquiv_ofFn]
  obtain ⟨h1, h2, h3, h4⟩ := coins_split P L (List.ofFn c₁) (List.ofFn c₂) (List.ofFn R₁)
    (List.ofFn R₂) (by simp) (by simp) (by simp) (by simp)
  simp only at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4, hA₁, hA₂, hb₁, hb₂]

lemma prod_append {α : Type} (χ : α → ℝ) (m : ℕ) (e₁ e₂ : Fin m → α) :
    ∏ j, χ (Fin.append e₁ e₂ j) = (∏ j, χ (e₁ j)) * ∏ j, χ (e₂ j) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Sum over the triple `(A, e, c)` of the `2m`-sample experiment as a sum over two blocks. -/
lemma sum_Ψ {M : Type} [AddCommMonoid M] (q n m P L : ℕ) [NeZero q]
    (F : Mat q n (m + m) → Vec q (m + m) → (Fin (2 * P + 2 * L) → Bool) → M) :
    ∑ A, ∑ e, ∑ c, F A e c =
      ∑ ω₁ : Om q n m P L, ∑ ω₂ : Om q n m P L, F (matJoin q n m (ω₁.2.1, ω₂.2.1))
        (Fin.append ω₁.2.2.1 ω₂.2.2.1) (coinEquiv P L ((ω₁.2.2.2, ω₂.2.2.2), (ω₁.1, ω₂.1))) := by
  calc ∑ A, ∑ e, ∑ c, F A e c
      = ∑ x : Mat q n (m + m) × Vec q (m + m) × (Fin (2 * P + 2 * L) → Bool),
          F x.1 x.2.1 x.2.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ p : Om q n m P L × Om q n m P L,
          F (Ψ q n m P L p).1 (Ψ q n m P L p).2.1 (Ψ q n m P L p).2.2 :=
        (Fintype.sum_equiv (Ψ q n m P L)
          (fun p => F (Ψ q n m P L p).1 (Ψ q n m P L p).2.1 (Ψ q n m P L p).2.2)
          (fun x => F x.1 x.2.1 x.2.2) fun p => rfl).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

end CityLWE.Agree

-- ===== Struct3 =====

set_option autoImplicit false
open Finset QAlgorithms.Complexity PPSLattice

namespace CityLWE.Agree

section
variable (q n m P L : ℕ) (χ : PMF (ZMod q)) (Sf : Str → Str)

/-- Weight of one LWE block. -/
noncomputable def μL (ω : Om q n m P L) : ℝ :=
  ((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * (∏ j, (χ (ω.2.2.1 j)).toReal) * ((2 : ℝ) ^ P)⁻¹)

/-- Unmasked guess of one LWE block with secret `s`. -/
def gL (s : Vec q n) (ω : Om q n m P L) : Vec q n :=
  maskedGuess q n m P Sf ω.2.1 (rhs ω.2.1 s ω.2.2.1) (maskOf q n (List.ofFn ω.1))
    (List.ofFn ω.2.2.2)

/-- Weight of one uniform block (without the mask). -/
noncomputable def βU (_y : Yb q n m P) : ℝ :=
  (q : ℝ)⁻¹ ^ (n * m) * (q : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ P)⁻¹

/-- Unmasked guess of one uniform block. -/
def hU (R : Fin L → Bool) (y : Yb q n m P) : Vec q n :=
  maskedGuess q n m P Sf y.1 y.2.1 (maskOf q n (List.ofFn R)) (List.ofFn y.2.2)

end

lemma weight_split (q : ℕ) (n m P L : ℕ) :
    (q : ℝ)⁻¹ ^ (n * (m + m)) * ((2 : ℝ) ^ (2 * P + 2 * L))⁻¹ =
      ((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * ((2 : ℝ) ^ P)⁻¹) *
        (((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * ((2 : ℝ) ^ P)⁻¹)) := by
  rw [mul_add, pow_add, show 2 * P + 2 * L = P + P + (L + L) by ring, pow_add, pow_add, pow_add]
  simp only [mul_inv]
  ring

lemma accLWE_eq (q n m P L : ℕ) [NeZero q] (χ : PMF (ZMod q)) (Sf : Str → Str) :
    agreeAccept q n m P L Sf ((joint q n (m + m) χ).map Prod.snd) =
      ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * ∑ ω₁ : Om q n m P L, ∑ ω₂ : Om q n m P L,
        μL q n m P L χ ω₁ * μL q n m P L χ ω₂ *
          (if gL q n m P L Sf s ω₁ = gL q n m P L Sf s ω₂ then 1 else 0) := by
  unfold agreeAccept
  rw [PMF.bind_map]
  simp only [joint, PMF.bind_bind, PMF.bind_map, toReal_bind, Function.comp_apply,
    uniformMat_toReal, iidVec_uniform_toReal, coinLaw_map_toReal]
  simp only [iidVec_toReal]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_Ψ q n m P L (fun A e c => (q : ℝ)⁻¹ ^ (n * (m + m)) * ((q : ℝ)⁻¹ ^ n *
      ((∏ j, (χ (e j)).toReal) * (((2 : ℝ) ^ (2 * P + 2 * L))⁻¹ *
        (if agreeBit q n m P L Sf A (rhs A s e) (List.ofFn c) then 1 else 0)))))]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [agreeBit_Ψ q n m P L Sf ω₁.2.1 ω₂.2.1 (rhs ω₁.2.1 s ω₁.2.2.1) (rhs ω₂.2.1 s ω₂.2.2.1)
    ω₁.2.2.2 ω₂.2.2.2 ω₁.1 ω₂.1 _ _ (colL_join _ _ _ _ _) (colR_join _ _ _ _ _)
    (vecL_rhs _ _ _ _ _ _ _ _) (vecR_rhs _ _ _ _ _ _ _ _), prod_append (fun x => (χ x).toReal)]
  have hw := weight_split q n m P L
  simp only [μL, decide_eq_true_eq]
  by_cases h : gL q n m P L Sf s ω₁ = gL q n m P L Sf s ω₂
  · have h' : maskedGuess q n m P Sf ω₁.2.1 (rhs ω₁.2.1 s ω₁.2.2.1) (maskOf q n (List.ofFn ω₁.1))
        (List.ofFn ω₁.2.2.2) =
        maskedGuess q n m P Sf ω₂.2.1 (rhs ω₂.2.1 s ω₂.2.2.1) (maskOf q n (List.ofFn ω₂.1))
        (List.ofFn ω₂.2.2.2) := h
    rw [if_pos h, if_pos h']
    linear_combination ((q : ℝ)⁻¹ ^ n * (∏ j, (χ (ω₁.2.2.1 j)).toReal) *
      (∏ j, (χ (ω₂.2.2.1 j)).toReal)) * hw
  · have h' : ¬ maskedGuess q n m P Sf ω₁.2.1 (rhs ω₁.2.1 s ω₁.2.2.1) (maskOf q n (List.ofFn ω₁.1))
        (List.ofFn ω₁.2.2.2) =
        maskedGuess q n m P Sf ω₂.2.1 (rhs ω₂.2.1 s ω₂.2.2.1) (maskOf q n (List.ofFn ω₂.1))
        (List.ofFn ω₂.2.2.2) := h
    rw [if_neg h, if_neg h']
    ring


lemma weight_splitU (q : ℕ) (n m P L : ℕ) :
    (q : ℝ)⁻¹ ^ (n * (m + m)) * ((q : ℝ)⁻¹ ^ (m + m) * ((2 : ℝ) ^ (2 * P + 2 * L))⁻¹) =
      ((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * (q : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ P)⁻¹) *
        (((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * (q : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ P)⁻¹)) := by
  rw [mul_add, pow_add, pow_add, show 2 * P + 2 * L = P + P + (L + L) by ring, pow_add, pow_add,
    pow_add]
  simp only [mul_inv]
  ring

lemma accU_eq (q n m P L : ℕ) [NeZero q] (Sf : Str → Str) :
    agreeAccept q n m P L Sf (uniformTranscript q n (m + m)) =
      ∑ ω₁ : Om q n m P L, ∑ ω₂ : Om q n m P L,
        (((2 : ℝ) ^ L)⁻¹ * βU q n m P ω₁.2) * (((2 : ℝ) ^ L)⁻¹ * βU q n m P ω₂.2) *
          (if hU q n m P L Sf ω₁.1 ω₁.2 = hU q n m P L Sf ω₂.1 ω₂.2 then 1 else 0) := by
  unfold agreeAccept
  simp only [uniformTranscript, PMF.bind_bind, PMF.bind_map, toReal_bind, Function.comp_apply,
    uniformMat_toReal, iidVec_uniform_toReal, coinLaw_map_toReal]
  simp only [Finset.mul_sum]
  rw [sum_Ψ q n m P L (fun A u c => (q : ℝ)⁻¹ ^ (n * (m + m)) * ((q : ℝ)⁻¹ ^ (m + m) *
      (((2 : ℝ) ^ (2 * P + 2 * L))⁻¹ *
        (if agreeBit q n m P L Sf A u (List.ofFn c) then 1 else 0))))]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  rw [agreeBit_Ψ q n m P L Sf ω₁.2.1 ω₂.2.1 ω₁.2.2.1 ω₂.2.2.1
    ω₁.2.2.2 ω₂.2.2.2 ω₁.1 ω₂.1 _ _ (colL_join _ _ _ _ _) (colR_join _ _ _ _ _)
    (vecL_append _ _ _ _) (vecR_append _ _ _ _)]
  have hw := weight_splitU q n m P L
  simp only [βU, decide_eq_true_eq]
  by_cases h : hU q n m P L Sf ω₁.1 ω₁.2 = hU q n m P L Sf ω₂.1 ω₂.2
  · have h' : maskedGuess q n m P Sf ω₁.2.1 ω₁.2.2.1 (maskOf q n (List.ofFn ω₁.1))
        (List.ofFn ω₁.2.2.2) =
        maskedGuess q n m P Sf ω₂.2.1 ω₂.2.2.1 (maskOf q n (List.ofFn ω₂.1))
        (List.ofFn ω₂.2.2.2) := h
    rw [if_pos h, if_pos h']
    linear_combination hw
  · have h' : ¬ maskedGuess q n m P Sf ω₁.2.1 ω₁.2.2.1 (maskOf q n (List.ofFn ω₁.1))
        (List.ofFn ω₁.2.2.2) =
        maskedGuess q n m P Sf ω₂.2.1 ω₂.2.2.1 (maskOf q n (List.ofFn ω₂.1))
        (List.ofFn ω₂.2.2.2) := h
    rw [if_neg h, if_neg h']
    ring


lemma rhs_rhs {q n m : ℕ} (A : Mat q n m) (r s : Vec q n) (e : Vec q m) :
    rhs A r (rhs A s e) = rhs A (s + r) e := by
  funext j
  simp only [rhs, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma ind_le (q n m P : ℕ) [NeZero q] (Sf : Str → Str) (A : Mat q n m) (s r : Vec q n)
    (e : Vec q m) (c : List Bool) :
    (if reply q n m P Sf A (rhs A (s + r) e) c = encVec q (s + r) then (1 : ℝ) else 0) ≤
      if maskedGuess q n m P Sf A (rhs A s e) r c = s then 1 else 0 := by
  by_cases h1 : reply q n m P Sf A (rhs A (s + r) e) c = encVec q (s + r)
  · have h2 : maskedGuess q n m P Sf A (rhs A s e) r c = s := by
      rw [maskedGuess_eq, rhs_rhs, h1, decodeVec_encVec, add_sub_cancel_right]
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    split_ifs <;> norm_num

/-- Success probability of the solver at a fixed secret. -/
noncomputable def Tsucc (q n m P : ℕ) [NeZero q] (χ : PMF (ZMod q)) (Sf : Str → Str) (s : Vec q n) : ℝ :=
  ∑ A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) * ((q : ℝ)⁻¹ ^ n *
    ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) *
      ∑ c : Fin P → Bool, ((2 : ℝ) ^ P)⁻¹ *
        (if reply q n m P Sf A (rhs A s e) (List.ofFn c) = encVec q s then 1 else 0))

lemma search_le (q n m L : ℕ) [NeZero q] (χ : PMF (ZMod q)) (S : RestrictedDec.Adversary) :
    searchProb q n m n χ S ≤
      ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * ∑ ω : Om q n m (S.p.eval n) L,
        μL q n m (S.p.eval n) L χ ω *
          (if gL q n m (S.p.eval n) L S.f s ω = s then 1 else 0) := by
  have hR : ∑ _R : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have h1 : searchProb q n m n χ S = ∑ s, Tsucc q n m (S.p.eval n) χ S.f s := by
    rw [searchProb_eq]
    simp only [Tsucc, Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : ∀ r : Vec q n, ∑ s, Tsucc q n m (S.p.eval n) χ S.f (s + r) =
      ∑ s, Tsucc q n m (S.p.eval n) χ S.f s :=
    fun r => Equiv.sum_comp (Equiv.addRight r) _
  calc searchProb q n m n χ S
      = ∑ _R : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ * ∑ s, Tsucc q n m (S.p.eval n) χ S.f s := by
        rw [← Finset.sum_mul, hR, one_mul, h1]
    _ = ∑ R : Fin L → Bool, ∑ s, ((2 : ℝ) ^ L)⁻¹ *
          Tsucc q n m (S.p.eval n) χ S.f (s + maskOf q n (List.ofFn R)) := by
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [← h2 (maskOf q n (List.ofFn R)), Finset.mul_sum]
    _ = ∑ s, ∑ R : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ *
          Tsucc q n m (S.p.eval n) χ S.f (s + maskOf q n (List.ofFn R)) := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun s _ => ?_
        simp only [Fintype.sum_prod_type, Tsucc, Finset.mul_sum]
        refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun A _ =>
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun c _ => ?_
        have hi := ind_le q n m (S.p.eval n) S.f A s (maskOf q n (List.ofFn R)) e (List.ofFn c)
        have hW : 0 ≤ ((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * ((q : ℝ)⁻¹ ^ n *
            ((∏ j, (χ (e j)).toReal) * ((2 : ℝ) ^ (S.p.eval n))⁻¹))) := by
          have : 0 ≤ ∏ j, (χ (e j)).toReal :=
            Finset.prod_nonneg fun j _ => ENNReal.toReal_nonneg
          positivity
        calc _ = (((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * ((q : ℝ)⁻¹ ^ n *
              ((∏ j, (χ (e j)).toReal) * ((2 : ℝ) ^ (S.p.eval n))⁻¹)))) *
              (if reply q n m (S.p.eval n) S.f A (rhs A (s + maskOf q n (List.ofFn R)) e)
                (List.ofFn c) = encVec q (s + maskOf q n (List.ofFn R)) then 1 else 0) := by ring
          _ ≤ (((2 : ℝ) ^ L)⁻¹ * ((q : ℝ)⁻¹ ^ (n * m) * ((q : ℝ)⁻¹ ^ n *
              ((∏ j, (χ (e j)).toReal) * ((2 : ℝ) ^ (S.p.eval n))⁻¹)))) *
              (if maskedGuess q n m (S.p.eval n) S.f A (rhs A s e) (maskOf q n (List.ofFn R))
                (List.ofFn c) = s then 1 else 0) := mul_le_mul_of_nonneg_left hi hW
          _ = _ := by
            rw [if_congr (show maskedGuess q n m (S.p.eval n) S.f A (rhs A s e)
              (maskOf q n (List.ofFn R)) (List.ofFn c) = s ↔
                gL q n m (S.p.eval n) L S.f s (R, A, e, c) = s from Iff.rfl) rfl rfl]
            simp only [μL]; ring

end CityLWE.Agree

-- ===== Final =====

set_option autoImplicit false
open Finset QAlgorithms.Complexity PPSLattice

namespace CityLWE.Agree

lemma bool_sum (K : ℕ) : ∑ _c : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma mat_sum (q n m : ℕ) [NeZero q] : ∑ _A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) = 1 := by
  have := pmf_sum_toReal (uniformMat q n m)
  simpa only [uniformMat_toReal] using this

lemma vec_sum (q m : ℕ) [NeZero q] : ∑ _u : Vec q m, (q : ℝ)⁻¹ ^ m = 1 := by
  have := pmf_sum_toReal (iidVec (uniformZq q) m)
  simpa only [iidVec_uniform_toReal] using this

lemma err_sum (q m : ℕ) [NeZero q] (χ : PMF (ZMod q)) :
    ∑ e : Vec q m, ∏ j, (χ (e j)).toReal = 1 := by
  have := pmf_sum_toReal (iidVec χ m)
  simpa only [iidVec_toReal] using this

lemma μL_sum (q n m P L : ℕ) [NeZero q] (χ : PMF (ZMod q)) :
    ∑ ω : Om q n m P L, μL q n m P L χ ω = 1 := by
  calc ∑ ω : Om q n m P L, μL q n m P L χ ω
      = ∑ _R : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ * ∑ _A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) *
          ∑ e : Vec q m, (∏ j, (χ (e j)).toReal) * ∑ _c : Fin P → Bool, ((2 : ℝ) ^ P)⁻¹ := by
        simp only [μL, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    _ = 1 := by
        simp only [bool_sum, mul_one, err_sum, mat_sum]

lemma βU_sum (q n m P : ℕ) [NeZero q] : ∑ y : Yb q n m P, βU q n m P y = 1 := by
  calc ∑ y : Yb q n m P, βU q n m P y
      = ∑ _A : Mat q n m, (q : ℝ)⁻¹ ^ (n * m) *
          ∑ _u : Vec q m, (q : ℝ)⁻¹ ^ m * ∑ _c : Fin P → Bool, ((2 : ℝ) ^ P)⁻¹ := by
        simp only [βU, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    _ = 1 := by simp only [bool_sum, mul_one, vec_sum, mat_sum]

/-- Shifting the labels by `Aᵀ r`. -/
def σU (q n m P : ℕ) (r : Vec q n) : Yb q n m P ≃ Yb q n m P where
  toFun y := (y.1, rhs y.1 r y.2.1, y.2.2)
  invFun y := (y.1, fun j => y.2.1 j - ∑ i, r i * y.1 i j, y.2.2)
  left_inv y := by
    obtain ⟨A, u, c⟩ := y
    simp only [Prod.mk.injEq, true_and, and_true]
    funext j; simp only [rhs]; ring
  right_inv y := by
    obtain ⟨A, u, c⟩ := y
    simp only [Prod.mk.injEq, true_and, and_true]
    funext j; simp only [rhs]; ring

lemma accU_le (q n m P L : ℕ) (hq : 2 ≤ q) (Sf : Str → Str) :
    haveI : NeZero q := ⟨by omega⟩
    agreeAccept q n m P L Sf (uniformTranscript q n (m + m)) ≤
      1 / (q : ℝ) ^ n + 1 / (2 : ℝ) ^ L := by
  have : NeZero q := ⟨by omega⟩
  have hb := collision_upper (X := Fin L → Bool) (Y := Yb q n m P) (V := Vec q n)
    (fun _ => ((2 : ℝ) ^ L)⁻¹) (βU q n m P) (fun _ => by positivity)
    (fun _ => by simp only [βU]; positivity) (bool_sum L) (βU_sum q n m P)
    (fun R => maskOf q n (List.ofFn R))
    (fun y => decodeVec q n (reply q n m P Sf y.1 y.2.1 (List.ofFn y.2.2)))
    (fun R => σU q n m P (maskOf q n (List.ofFn R))) (fun _ _ => rfl)
    (hU q n m P L Sf) (fun _ _ => rfl) (1 / (q : ℝ) ^ n + 1 / (2 : ℝ) ^ L)
    (fun v => mask_mass q n L (by omega) v)
  rw [accU_eq]
  refine le_of_eq_of_le ?_ hb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Fintype.sum_prod_type]

theorem agreement_bound (q n m L : ℕ) (hq : 2 ≤ q) (hL : q ^ n * 2 ^ n ≤ 2 ^ L)
    (χ : PMF (ZMod q)) (S : RestrictedDec.Adversary) :
    (q : ℝ) ^ n / ((q : ℝ) ^ n - 1) *
        (searchProb q n m n χ S - 1 / (q : ℝ) ^ n) ^ 2 - 1 / (2 : ℝ) ^ n ≤
      |agreeAccept q n m (S.p.eval n) L S.f ((joint q n (m + m) χ).map Prod.snd) -
        agreeAccept q n m (S.p.eval n) L S.f (uniformTranscript q n (m + m))| := by
  haveI : NeZero q := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc _ = (-1 : ℝ) := by norm_num
      _ ≤ _ := le_trans (by norm_num) (abs_nonneg _)
  set P := S.p.eval n with hP
  set Nr : ℝ := (q : ℝ) ^ n with hNr
  set p := searchProb q n m n χ S with hp
  set a := agreeAccept q n m P L S.f ((joint q n (m + m) χ).map Prod.snd) with ha
  set b := agreeAccept q n m P L S.f (uniformTranscript q n (m + m)) with hb
  set p' := ∑ s : Vec q n, (q : ℝ)⁻¹ ^ n * ∑ ω : Om q n m P L,
      μL q n m P L χ ω * (if gL q n m P L S.f s ω = s then 1 else 0) with hp'
  have hcard : (Fintype.card (Vec q n) : ℝ) = Nr := by
    rw [hNr]; simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  have hinv : 1 / Nr = (q : ℝ)⁻¹ ^ n := by rw [hNr, one_div, inv_pow]
  have h2n : (2 : ℝ) ^ n ≤ Nr := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) n
  have h2 : (2 : ℝ) ≤ Nr := le_trans (by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn) h2n
  have hNcard : 2 ≤ Fintype.card (Vec q n) := by
    have : (2 : ℝ) ≤ (Fintype.card (Vec q n) : ℝ) := hcard ▸ h2
    exact_mod_cast this
  have hpp : p ≤ p' := search_le q n m L χ S
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hlow : 1 / Nr + Nr / (Nr - 1) * (p' - 1 / Nr) ^ 2 ≤ a := by
    have hc := collision_lower (μL q n m P L χ) (μL_sum q n m P L χ) (gL q n m P L S.f) hNcard
    rw [hcard] at hc
    have e1 : 1 / Nr * ∑ s : Vec q n, ∑ ω : Om q n m P L,
        μL q n m P L χ ω * (if gL q n m P L S.f s ω = s then 1 else 0) = p' := by
      rw [hp', Finset.mul_sum, hinv]
    have e2 : 1 / Nr * ∑ s : Vec q n, ∑ ω₁ : Om q n m P L, ∑ ω₂ : Om q n m P L,
        μL q n m P L χ ω₁ * μL q n m P L χ ω₂ *
          (if gL q n m P L S.f s ω₁ = gL q n m P L S.f s ω₂ then 1 else 0) = a := by
      rw [ha, accLWE_eq, Finset.mul_sum, hinv]
    rw [e1, e2] at hc
    exact hc
  have hup : b ≤ 1 / Nr + 1 / (2 : ℝ) ^ L := accU_le q n m P L hq S.f
  have hLn : 1 / (2 : ℝ) ^ L ≤ 1 / (2 : ℝ) ^ n := by
    have h1 : 2 ^ n ≤ 2 ^ L :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) hL
    have h1' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ L := by exact_mod_cast h1
    exact one_div_le_one_div_of_le (by positivity) h1'
  have hK : 0 ≤ Nr / (Nr - 1) := div_nonneg (by linarith) (by linarith)
  by_cases hc : 1 / Nr ≤ p
  · have hsq : (p - 1 / Nr) ^ 2 ≤ (p' - 1 / Nr) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have := mul_le_mul_of_nonneg_left hsq hK
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have hc : p < 1 / Nr := not_le.mp hc
    have hsq : (p - 1 / Nr) ^ 2 ≤ (1 / Nr) ^ 2 := by
      have hN0 : 0 < 1 / Nr := by positivity
      nlinarith
    have hval : Nr / (Nr - 1) * (1 / Nr) ^ 2 = 1 / (Nr * (Nr - 1)) := by
      have : Nr - 1 ≠ 0 := by linarith
      have : Nr ≠ 0 := by linarith
      field_simp
    have hden : (2 : ℝ) ^ n ≤ Nr * (Nr - 1) := by nlinarith
    have hfin : 1 / (Nr * (Nr - 1)) ≤ 1 / (2 : ℝ) ^ n :=
      one_div_le_one_div_of_le (by positivity) hden
    have := mul_le_mul_of_nonneg_left hsq hK
    refine le_trans ?_ (abs_nonneg _)
    linarith

end CityLWE.Agree

open QAlgorithms.Complexity PPSLattice CityLWE

theorem solution (q n m L : ℕ) (hq : 2 ≤ q) (hL : q ^ n * 2 ^ n ≤ 2 ^ L)
    (χ : PMF (ZMod q)) (S : RestrictedDec.Adversary) :
    (q : ℝ) ^ n / ((q : ℝ) ^ n - 1) *
        (searchProb q n m n χ S - 1 / (q : ℝ) ^ n) ^ 2 - 1 / (2 : ℝ) ^ n ≤
      |agreeAccept q n m (S.p.eval n) L S.f ((joint q n (m + m) χ).map Prod.snd) -
        agreeAccept q n m (S.p.eval n) L S.f (uniformTranscript q n (m + m))| :=
  CityLWE.Agree.agreement_bound q n m L hq hL χ S
