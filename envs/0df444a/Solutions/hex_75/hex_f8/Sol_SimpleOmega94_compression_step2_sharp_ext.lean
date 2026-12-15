-- Prove2me | solution 1 for SimpleOmega94.compression_step2_sharp_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T03:44:56.994833+00:00
-- url     : https://prove2.me/submissions/d8d85981-b845-4e29-8182-92d55caaeebf

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Theorems.hex_48.hex_db.Thm_SimpleOmega94_compression_batcher
import Theorems.hex_9e.hex_9b.Thm_SimpleOmega94_compression_stream_pack
import Theorems.hex_27.hex_44.Thm_SimpleOmega94_compression_step2_sharp_transport
import Theorems.hex_16.hex_83.Thm_SimpleOmega94_compression_step2_ext_stage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.Step2SharpExt

/-! ## Section 1: Core Modular Compilation, Bit Utilities, and Run-Decomposition Lemmas -/

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => e.elim0
  ext_deg_le_one := fun b => by
    have hsub : (Finset.univ.filter fun vp : Σ _v : Fin 1, Fin d =>
        (Sum.inr vp.2 : Fin 0 ⊕ Fin d) = Sum.inr b) ⊆ {⟨0, b⟩} := by
      intro ⟨v, p⟩ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq,
        Finset.mem_singleton] at hv ⊢
      exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq hv)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  table := fun _ => f

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) : (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet; simp

private lemma singleVertNet_triv {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) : (singleVertNet d f).isTrivalent := fun _ => hd

private lemma netVol_le_of_exists {K : Type} [Field K] {n : ℕ} {U : (Fin n → Bool) → K}
    (N : TensorNet K n) (hT : N.isTrivalent) (hE : N.eval = U) : netVol K U ≤ N.size :=
  Nat.sInf_le ⟨N, hT, hE, rfl⟩

private lemma prod_eq_ite_of_zero_or_one {K : Type} [Field K] {ι : Type} [Fintype ι]
    (f : ι → K) (h01 : ∀ i, f i = 0 ∨ f i = 1) :
    (∏ i : ι, f i) = if ∀ i : ι, f i = 1 then 1 else 0 := by
  by_cases h : ∀ i : ι, f i = 1
  · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => h i
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi0 : f i = 0 := (h01 i).resolve_right hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi0

private lemma sum_ite_eq_val {K : Type} [Field K] {α : Type} {inst : Fintype α}
    (a₀ : α) {dec : ∀ a : α, Decidable (a = a₀)} (v : K) :
    (@Finset.univ α inst).sum (fun a => @ite K (a = a₀) (dec a) v 0) = v := by
  let : Fintype α := inst
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
    (arity : Mod → ℕ)
    (net : ∀ m : Mod, TensorNet K (arity m))
    (hTriv : ∀ m : Mod, (net m).isTrivalent)
    (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x =
          ∑ assign : IntVar → Bool,
            ∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + nExt := by
  have hMod := SimpleOmega94.compression_prep.2.2.1 K nExt 0 Fin.elim0 (fun r => r.elim0)
    IntVar Mod (fun _ => none) arity net hTriv wire
  obtain ⟨N, hDeg, hEval, hSize⟩ := hMod
  refine ⟨N, fun v => (hDeg v).elim id (fun ⟨r, _⟩ => r.elim0), ?_, ?_⟩
  · intro x
    rw [hEval x]
    refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun m _ => ?_
    rfl
  · refine le_trans hSize ?_
    dsimp only
    have hsum : (∑ m : Mod, ((net m).numVerts + (net m).numIntEdges + 3 * arity m)) ≤
        ∑ m : Mod, 3 * (net m).size := by
      refine Finset.sum_le_sum fun m _ => ?_
      change (net m).numVerts + (net m).numIntEdges + 3 * arity m ≤
        3 * ((net m).numVerts + (net m).numIntEdges + arity m)
      omega
    omega

private lemma exists_trivalent_any {K : Type} [Field K] (t : ℕ) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K t, N.isTrivalent ∧ N.eval = f := by
  let Node := Σ k : Fin (t + 1), Fin k.1 → Bool
  let rootNode : Node := ⟨⟨0, by omega⟩, Fin.elim0⟩
  let childNode (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool) : Node :=
    ⟨⟨k.1 + 1, by omega⟩, Fin.snoc w bit⟩
  let Mod := Unit ⊕ (Σ k : Fin t, (Fin k.1 → Bool) × Bool) ⊕ (Fin t → Bool)
  let arity : Mod → ℕ
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr _) => 1
  let net : ∀ m : Mod, TensorNet K (arity m)
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl ⟨_, _, bit⟩) =>
        singleVertNet 3 (fun a => if a 2 = (a 0 && (a 1 == bit)) then 1 else 0)
    | Sum.inr (Sum.inr w) => singleVertNet 1 (fun a => if a 0 = true then f w else 1)
  have hTriv : ∀ m : Mod, (net m).isTrivalent := by
    rintro (⟨⟩ | ⟨k, w, bit⟩ | w)
    · exact singleVertNet_triv (d := 1) (by omega) _
    · exact singleVertNet_triv (d := 3) (by omega) _
    · exact singleVertNet_triv (d := 1) (by omega) _
  let wire : ∀ m : Mod, Fin (arity m) → Node ⊕ Fin t
    | Sum.inl (), _ => Sum.inl rootNode
    | Sum.inr (Sum.inl ⟨k, w, bit⟩), p =>
        if p.1 = 0 then Sum.inl ⟨⟨k.1, by omega⟩, w⟩
        else if p.1 = 1 then Sum.inr k
        else Sum.inl (childNode k w bit)
    | Sum.inr (Sum.inr w), _ => Sum.inl ⟨⟨t, by omega⟩, w⟩
  obtain ⟨N, hT, hE, _⟩ := compileTrivModNet Node Mod arity net hTriv wire
  refine ⟨N, hT, funext fun x => ?_⟩
  rw [hE x]
  let good : Node → Bool := fun ⟨⟨kv, hkv⟩, w⟩ =>
    decide (∀ i : Fin kv, w i = x ⟨i.1, by omega⟩)
  have hterm : ∀ assign : Node → Bool,
      (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
      if assign = good then f x else 0 := by
    intro assign
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    have hroot : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
        if assign rootNode = true then 1 else 0 := singleVertNet_eval 1 _ _
    have hmid : (∏ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p))) =
        if ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        then 1 else 0 := by
      have h01 : ∀ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 0 ∨
          (net (Sum.inr (Sum.inl u))).eval (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 1 := by
        rintro ⟨k, w, bit⟩
        have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
            if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
            then 1 else 0 := singleVertNet_eval 3 _ _
        rw [hstep]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hiff : (∀ u : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl u))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl u)) p)) = 1) ↔
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        constructor
        · intro hall k w bit
          have h1 := hall ⟨k, w, bit⟩
          have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
              (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
              if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
              then 1 else 0 := singleVertNet_eval 3 _ _
          rw [hstep] at h1
          by_contra hne; rw [if_neg hne] at h1; exact zero_ne_one h1
        · rintro hall ⟨k, w, bit⟩
          have hstep : (net (Sum.inr (Sum.inl ⟨k, w, bit⟩))).eval
              (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl ⟨k, w, bit⟩)) p)) =
              if assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
              then 1 else 0 := singleVertNet_eval 3 _ _
          rw [hstep, if_pos (hall k w bit)]
      by_cases hp : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · rw [if_pos (hiff.mpr hp), if_pos hp]
      · rw [if_neg (mt hiff.mp hp), if_neg hp]
    rw [hroot, hmid]
    by_cases hgood : assign = good
    · subst hgood
      have h1 : good rootNode = true := by simp [good, rootNode]
      have h2 : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          good (childNode k w bit) = (good ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        intro k w bit; dsimp only [good, childNode]
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro h; refine ⟨fun i => ?_, ?_⟩
          · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
          · simpa [Fin.snoc] using (h ⟨k.1, by omega⟩).symm
        · rintro ⟨hw, hb⟩ ⟨i, hi⟩
          by_cases hlt : i < k.1
          · simpa [Fin.snoc, hlt] using hw ⟨i, hlt⟩
          · have heq : i = k.1 := by omega
            subst heq; simpa [Fin.snoc] using hb.symm
      rw [if_pos h1, if_pos h2, one_mul, one_mul, if_pos rfl]
      have hleaf : ∀ z : Fin t → Bool,
          (net (Sum.inr (Sum.inr z))).eval (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
          if z = x then f x else 1 := by
        intro z
        have hgz : good ⟨⟨t, by omega⟩, z⟩ = true ↔ z = x := by simp [good, funext_iff]
        have hstep : (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
            if good ⟨⟨t, by omega⟩, z⟩ = true then f z else 1 := singleVertNet_eval 1 _ _
        rw [hstep]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos (hgz.mpr rfl), if_pos rfl]
        · rw [if_neg (mt hgz.mp hzx), if_neg hzx]
      simp_rw [hleaf]
      rw [Finset.prod_eq_single x]
      · rw [if_pos rfl]
      · intro z _ hzx; rw [if_neg hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · rw [if_neg hgood]
      by_cases hcond : assign rootNode = true ∧
          ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · exfalso; apply hgood; funext ⟨⟨kv, hkv⟩, w⟩
        induction kv with
        | zero =>
          have hw : w = Fin.elim0 := funext fun i => i.elim0
          subst hw; exact hcond.1.trans (by simp [good])
        | succ k ih =>
          let w0 : Fin k → Bool := fun i => w ⟨i.1, by dsimp only; omega⟩
          let bit : Bool := w ⟨k, by dsimp only; omega⟩
          have hw : w = Fin.snoc w0 bit := by
            funext ⟨i, hi⟩
            by_cases hlt : i < k
            · simp [Fin.snoc, hlt, w0]
            · have heq : i = k := by dsimp only at hi; omega
              subst heq; simp [Fin.snoc, bit]
          have hch : (⟨⟨k + 1, hkv⟩, w⟩ : Node) = childNode ⟨k, by omega⟩ w0 bit := by
            simp [childNode, hw]
          rw [hch, hcond.2 ⟨k, by omega⟩ w0 bit, ih (by omega) w0]
          dsimp only [good, childNode]
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨hw', hb'⟩ ⟨i, hi⟩
            by_cases hlt : i < k
            · simpa [Fin.snoc, hlt] using hw' ⟨i, hlt⟩
            · have heq : i = k := by omega
              subst heq; simpa [Fin.snoc] using hb'.symm
          · intro h; refine ⟨fun i => ?_, ?_⟩
            · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
            · simpa [Fin.snoc] using (h ⟨k, by omega⟩).symm
      · by_cases hr : assign rootNode = true
        · have hnot : ¬ ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
              assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) :=
            fun h2 => hcond ⟨hr, h2⟩
          rw [if_pos hr, if_neg hnot, one_mul, zero_mul]
        · rw [if_neg hr, zero_mul]
  simp_rw [hterm]
  exact sum_ite_eq_val good (f x)

private lemma exists_trivalent_of_netVol {K : Type} [Field K] {n : ℕ}
    (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  have hne : { s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = s }.Nonempty := by
    obtain ⟨N, hT, hE⟩ := exists_trivalent_any n U
    exact ⟨N.size, N, hT, hE, rfl⟩
  exact Nat.sInf_mem hne

private def natToBits (B n : ℕ) : Fin B → Bool :=
  fun i => Nat.testBit n i.1

private lemma bitsToNat_natToBits (B n : ℕ) (hn : n < 2 ^ B) :
    bitsToNat (natToBits B n) = n := by
  induction B generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this; simp [bitsToNat]
  | succ B ih =>
    unfold bitsToNat natToBits
    rw [Fin.sum_univ_castSucc]
    have hlow : (∑ i : Fin B, if Nat.testBit n i.1 then 2 ^ i.1 else 0) = n % 2 ^ B := by
      have h1 : ∀ i : Fin B, Nat.testBit n i.1 = Nat.testBit (n % 2 ^ B) i.1 := by
        intro i; rw [Nat.testBit_mod_two_pow]; simp [i.2]
      simp_rw [h1]
      exact ih (n % 2 ^ B) (Nat.mod_lt n (Nat.two_pow_pos B))
    have hhi : Nat.testBit n B = decide (2 ^ B ≤ n) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hq : n / 2 ^ B < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B)]; rw [pow_succ] at hn; omega
      by_cases hge : 2 ^ B ≤ n
      · have hq1 : n / 2 ^ B = 1 := by
          have : 1 ≤ n / 2 ^ B := (Nat.le_div_iff_mul_le (Nat.two_pow_pos B)).mpr (by omega)
          omega
        simp [hge, hq1]
      · have hq0 : n / 2 ^ B = 0 := Nat.div_eq_of_lt (by omega)
        simp [hge, hq0]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    simp only [hlow, hhi]
    by_cases hge : 2 ^ B ≤ n
    · rw [if_pos (by simp [hge])]
      have hmod : n % 2 ^ B = n - 2 ^ B := by
        have hq1 : n / 2 ^ B = 1 := by
          have hq : n / 2 ^ B < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B)]; rw [pow_succ] at hn; omega
          have : 1 ≤ n / 2 ^ B := (Nat.le_div_iff_mul_le (Nat.two_pow_pos B)).mpr (by omega)
          omega
        have := Nat.div_add_mod n (2 ^ B); rw [hq1] at this; omega
      omega
    · rw [if_neg (by simp [hge]), Nat.mod_eq_of_lt (by omega)]; omega

private lemma natToBits_bitsToNat (B : ℕ) (b : Fin B → Bool) :
    natToBits B (bitsToNat b) = b := by
  induction B with
  | zero => funext i; exact i.elim0
  | succ B ih =>
    have hval : bitsToNat b =
        bitsToNat (fun i : Fin B => b i.castSucc) + if b (Fin.last B) then 2 ^ B else 0 := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hlow_lt : bitsToNat (fun i : Fin B => b i.castSucc) < 2 ^ B := bitsToNat_lt _
    funext ⟨i, hi⟩
    unfold natToBits
    by_cases hlt : i < B
    · have hmod : (bitsToNat b) % 2 ^ B = bitsToNat (fun j : Fin B => b j.castSucc) := by
        rw [hval]; split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlow_lt]
        · rw [Nat.add_zero, Nat.mod_eq_of_lt hlow_lt]
      have htb : Nat.testBit (bitsToNat b) i = Nat.testBit ((bitsToNat b) % 2 ^ B) i := by
        rw [Nat.testBit_mod_two_pow]; simp [hlt]
      rw [htb, hmod]
      have := congrFun (ih (fun j : Fin B => b j.castSucc)) ⟨i, hlt⟩
      simpa [natToBits] using this
    · have heq : i = B := by omega
      have hbi : b ⟨i, hi⟩ = b (Fin.last B) := congrArg b (Fin.ext heq)
      dsimp only
      rw [hbi, heq, Nat.testBit, Nat.shiftRight_eq_div_pow, hval]
      cases hb : b (Fin.last B)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hlow_lt]; rfl
      · simp only [↓reduceIte]
        rw [Nat.add_div_right _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hlow_lt]; rfl

private lemma bitsToNat_inj {B : ℕ} {a b : Fin B → Bool} (h : bitsToNat a = bitsToNat b) :
    a = b := by
  have h1 := congrArg (natToBits B) h
  rwa [natToBits_bitsToNat, natToBits_bitsToNat] at h1

private lemma bitsToNat_ext_zero {B : ℕ} (b : Fin B → Bool) :
    bitsToNat (fun q : Fin (B + 1) => if hq : q.1 < B then b ⟨q.1, hq⟩ else false) =
      bitsToNat b := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
    Bool.false_eq_true, ↓reduceIte, add_zero]

private lemma pow_clog_le (n : ℕ) : 2 ^ max 1 (Nat.clog 2 n) ≤ max 2 (2 * n) := by
  by_cases hn : n ≤ 1
  · have hclog : Nat.clog 2 n = 0 := by
      interval_cases n <;> simp
    rw [hclog, max_eq_left (by omega : 0 ≤ 1)]; omega
  · have hpos : 1 ≤ Nat.clog 2 n := by
      by_contra hlt; push Not at hlt
      have h0 : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (by omega : 1 < 2) n
      rw [h0] at hle; omega
    rw [max_eq_right hpos]
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle; push Not at hle
      have : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by omega)).mpr hle
      omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega

private lemma le_pow_clog (n : ℕ) : n ≤ 2 ^ max 1 (Nat.clog 2 n) :=
  le_trans (Nat.le_pow_clog (by omega) n)
    (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))

private lemma clog_mono {a b : ℕ} (h : a ≤ b) : max 1 (Nat.clog 2 a) ≤ max 1 (Nat.clog 2 b) :=
  max_le_max_left 1 (Nat.clog_mono_right 2 h)

private lemma prefSum_add_le {R : ℕ} (len : Fin R → ℕ) (r : Fin R) :
    (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r ≤
      ∑ r' : Fin R, len r' := by
  have hsplit : (∑ r' : Fin R, len r') =
      (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') +
      (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => ¬ (r'.1 < r.1)), len r') :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hge : len r ≤ ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => ¬ (r'.1 < r.1)), len r' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Nat.lt_irrefl _⟩)
  omega

private lemma prefSum_lt_of_lt {R : ℕ} (len : Fin R → ℕ) {r₁ r₂ : Fin R} (hlt : r₁.1 < r₂.1) :
    (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1), len r') + len r₁ ≤
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1), len r' := by
  let S₁ := Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1)
  let S₂ := Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1)
  have hsub : insert r₁ S₁ ⊆ S₂ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hx ⊢
    rcases hx with rfl | hx <;> omega
  have hnotmem : r₁ ∉ S₁ := by simp [S₁]
  calc (∑ r' ∈ S₁, len r') + len r₁
      = ∑ r' ∈ insert r₁ S₁, len r' := by rw [Finset.sum_insert hnotmem, add_comm]
    _ ≤ ∑ r' ∈ S₂, len r' := Finset.sum_le_sum_of_subset hsub

private lemma prefSum_run_unique {R : ℕ} (len : Fin R → ℕ) {pos : ℕ}
    {r₁ r₂ : Fin R}
    (h1a : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1), len r') ≤ pos)
    (h1b : pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₁.1), len r') + len r₁)
    (h2a : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1), len r') ≤ pos)
    (h2b : pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₂.1), len r') + len r₂) :
    r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have := prefSum_lt_of_lt len hlt; omega
  · have := prefSum_lt_of_lt len hgt; omega

private lemma prefSum_exists_run {R : ℕ} (len : Fin R → ℕ) {pos : ℕ}
    (hpos : pos < ∑ r : Fin R, len r) :
    ∃ r : Fin R,
      (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') ≤ pos ∧
      pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r := by
  have hne : (Finset.univ.filter fun r : Fin R =>
      pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k : ℕ, k ≤ R →
        (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < k), len r') ≤ pos := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        let rk : Fin R := ⟨k, by omega⟩
        have hstep : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < k + 1), len r') =
            (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < k), len r') + len rk := by
          have heq : Finset.univ.filter (fun r' : Fin R => r'.1 < k + 1) =
              insert rk (Finset.univ.filter (fun r' : Fin R => r'.1 < k)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, rk]; omega
          rw [heq, Finset.sum_insert (by simp [rk]), add_comm]
        rw [hstep]
        have hnot : rk ∉ Finset.univ.filter (fun r : Fin R =>
            pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r) := by
          rw [hemp]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, rk] at hnot
        exact hnot
    have hR := hall R le_rfl
    have hfull : Finset.univ.filter (fun r' : Fin R => r'.1 < R) = Finset.univ := by
      ext x; simp
    rw [hfull] at hR; omega
  let S := Finset.univ.filter fun r : Fin R =>
    pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), len r') + len r
  let r₀ := S.min' hne
  have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hne
  have hr₀_lt : pos < (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₀.1), len r') + len r₀ :=
    (Finset.mem_filter.mp hr₀_mem).2
  refine ⟨r₀, ?_, hr₀_lt⟩
  by_cases hz : r₀.1 = 0
  · have hem : Finset.univ.filter (fun r' : Fin R => r'.1 < r₀.1) = ∅ := by
      ext x; simp [hz]
    rw [hem]; simp
  · let rprev : Fin R := ⟨r₀.1 - 1, by omega⟩
    have hlt_prev : rprev < r₀ := by simp [Fin.lt_def, rprev]; omega
    have hnot : rprev ∉ S := fun h => not_lt_of_ge (Finset.min'_le S rprev h) hlt_prev
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, S] at hnot
    have heq : (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r₀.1), len r') =
        (∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < rprev.1), len r') + len rprev := by
      have hs : Finset.univ.filter (fun r' : Fin R => r'.1 < r₀.1) =
          insert rprev (Finset.univ.filter (fun r' : Fin R => r'.1 < rprev.1)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, rprev]; omega
      rw [hs, Finset.sum_insert (by simp [rprev]), add_comm]
    rw [heq]; exact hnot

private lemma fin_pigeonhole_surj {R M : ℕ} (len dstOff : Fin R → ℕ)
    (htot : ∑ r : Fin R, len r = M)
    (hlt : ∀ (r : Fin R) (q : ℕ), q < len r → dstOff r + q < M)
    (hinj : ∀ (r₁ r₂ : Fin R) (q₁ q₂ : ℕ), q₁ < len r₁ → q₂ < len r₂ →
      dstOff r₁ + q₁ = dstOff r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂) :
    ∀ p : ℕ, p < M → ∃ (r : Fin R) (q : ℕ), q < len r ∧ dstOff r + q = p := by
  let f : (Σ r : Fin R, Fin (len r)) → Fin M := fun rq =>
    ⟨dstOff rq.1 + rq.2.1, hlt rq.1 rq.2.1 rq.2.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ heq
    have hv : dstOff r₁ + q₁.1 = dstOff r₂ + q₂.1 := congrArg Fin.val heq
    obtain ⟨hr, hq⟩ := hinj r₁ r₂ q₁.1 q₂.1 q₁.2 q₂.2 hv
    subst hr; exact Sigma.ext rfl (heq_of_eq (Fin.ext hq))
  have hcard : Fintype.card (Σ r : Fin R, Fin (len r)) = Fintype.card (Fin M) := by
    rw [Fintype.card_sigma]; simp [htot]
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2
  intro p hp
  obtain ⟨⟨r, q⟩, hrq⟩ := hf_surj ⟨p, hp⟩
  exact ⟨r, q.1, q.2, congrArg Fin.val hrq⟩

/-! ## Section 3: Part 2 — Single-Stage Dyadic External-Bit Forwarding (`extForwardStageNet`) -/

private lemma extForwardStage_unique
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (R_out R_in D_out D_in : ℕ)
    (srcRunLen srcRunDstOff : Fin S_src → Fin R_out → ℕ)
    (edgeIdOut lenOut : Fin S_src → Fin D_out → ℕ)
    (edgeIdIn lenIn : Fin S_dst → Fin D_in → ℕ)
    (dstRunLen dstRunOutOff : Fin S_dst → Fin R_in → ℕ)
    (hV1 : ∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
      edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂)
    (hV2 : ∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
      edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂)
    (hV3 : ∀ i : Fin S_src,
      (∑ r : Fin R_out, srcRunLen i r) = (∑ d : Fin D_out, lenOut i d) ∧
      (∑ d : Fin D_out, lenOut i d) ≤ cap_src i ∧
      (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r →
        srcRunDstOff i r + q < ∑ d : Fin D_out, lenOut i d) ∧
      (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < srcRunLen i r₁ → q₂ < srcRunLen i r₂ →
        srcRunDstOff i r₁ + q₁ = srcRunDstOff i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
    (hV4 : ∀ i d, 0 < lenOut i d →
      ∃ j d', 0 < lenIn j d' ∧ edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d)
    (hV5 : ∀ j d', 0 < lenIn j d' →
      ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
    (hV6 : ∀ j : Fin S_dst,
      (∑ r : Fin R_in, dstRunLen j r) = (∑ d : Fin D_in, lenIn j d) ∧
      (∑ d : Fin D_in, lenIn j d) ≤ cap_dst j ∧
      (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r →
        dstRunOutOff j r + q < ∑ d : Fin D_in, lenIn j d) ∧
      (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < dstRunLen j r₁ → q₂ < dstRunLen j r₂ →
        dstRunOutOff j r₁ + q₁ = dstRunOutOff j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
    (vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool) :
    let prefSrc (i : Fin S_src) (r : Fin R_out) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), srcRunLen i r'
    let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
    let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
      ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
    let prefDst (j : Fin S_dst) (r : Fin R_in) : ℕ :=
      ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), dstRunLen j r'
    let totDst (j : Fin S_dst) : ℕ := ∑ r : Fin R_in, dstRunLen j r
    ∃! vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool,
      (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → vDst j pos = false) ∧
      (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
        ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
          srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
        ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
        ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
          prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
        ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
          vDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = vSrc i ⟨prefSrc i r_s + q_s, h2⟩) := by
  intro prefSrc prefOut prefIn prefDst totDst
  -- Construct intermediate `vOut`, `vIn`, and final `vDst0`
  let vOut : ∀ i : Fin S_src, Fin (cap_src i) → Bool := fun i pos =>
    if h : pos.1 < ∑ d : Fin D_out, lenOut i d then
      have hsurj := fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i)
        (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2 pos.1 h
      let r := Classical.choose hsurj
      let q := Classical.choose (Classical.choose_spec hsurj)
      have hq : q < srcRunLen i r := (Classical.choose_spec (Classical.choose_spec hsurj)).1
      vSrc i ⟨prefSrc i r + q, by
        have := prefSum_add_le (srcRunLen i) r; have h3 := (hV3 i).1; have h4 := (hV3 i).2.1
        dsimp only [prefSrc]; omega⟩
    else false
  let vIn : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool := fun j pos =>
    if h : pos.1 < ∑ d : Fin D_in, lenIn j d then
      have hrun := prefSum_exists_run (lenIn j) h
      let d' := Classical.choose hrun
      have hd'_spec := Classical.choose_spec hrun
      have hd'_pos : 0 < lenIn j d' := by dsimp only [d']; omega
      have hsrc_ex := hV5 j d' hd'_pos
      let i := Classical.choose hsrc_ex
      let d := Classical.choose (Classical.choose_spec hsrc_ex)
      have hid_spec := Classical.choose_spec (Classical.choose_spec hsrc_ex)
      let q_ch := pos.1 - prefIn j d'
      vOut i ⟨prefOut i d + q_ch, by
        have := prefSum_add_le (lenOut i) d; have h4 := (hV3 i).2.1
        dsimp only [prefOut, prefIn, q_ch, i, d, d'] at hd'_spec hid_spec this h4 ⊢; omega⟩
    else false
  let vDst0 : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool := fun j pos =>
    if h : pos.1 < totDst j then
      have hsurj := fin_pigeonhole_surj (dstRunLen j) (dstRunOutOff j)
        (hV6 j).1 (hV6 j).2.2.1 (hV6 j).2.2.2 pos.1 (by rw [← (hV6 j).1]; exact h)
      let r := Classical.choose hsurj
      let q := Classical.choose (Classical.choose_spec hsurj)
      have hq : q < dstRunLen j r := (Classical.choose_spec (Classical.choose_spec hsurj)).1
      vIn j ⟨prefDst j r + q, by
        have := prefSum_add_le (dstRunLen j) r; have h5 := (hV6 j).1; have h6 := (hV6 j).2.1
        dsimp only [prefDst]; omega⟩
    else false
  -- Verify `vOut` formula on every `(i, r_s, q_s)`
  have hvOut_eq : ∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ) (hq : q_s < srcRunLen i r_s)
      (h1 : srcRunDstOff i r_s + q_s < cap_src i) (h2 : prefSrc i r_s + q_s < cap_src i),
      vOut i ⟨srcRunDstOff i r_s + q_s, h1⟩ = vSrc i ⟨prefSrc i r_s + q_s, h2⟩ := by
    intro i r_s q_s hq h1 h2
    have hlt : srcRunDstOff i r_s + q_s < ∑ d : Fin D_out, lenOut i d := (hV3 i).2.2.1 r_s q_s hq
    dsimp only [vOut]; rw [dif_pos hlt]
    have hsp := Classical.choose_spec (Classical.choose_spec
      (fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i) (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2
        (srcRunDstOff i r_s + q_s) hlt))
    obtain ⟨hr, hqe⟩ := (hV3 i).2.2.2 _ r_s _ q_s hsp.1 hq hsp.2
    congr 1; exact Fin.ext (by dsimp only; exact congrArg₂ (· + ·) (congrArg (prefSrc i) hr) hqe)
  -- Verify `vIn` formula on every matching channel `(i, d, j, d', q_ch)`
  have hvIn_eq : ∀ (i : Fin S_src) (d : Fin D_out) (j : Fin S_dst) (d' : Fin D_in)
      (hlo : 0 < lenOut i d) (hli : 0 < lenIn j d') (heid : edgeIdIn j d' = edgeIdOut i d)
      (q_ch : ℕ) (hq : q_ch < lenOut i d)
      (h1 : prefIn j d' + q_ch < cap_dst j) (h2 : prefOut i d + q_ch < cap_src i),
      vIn j ⟨prefIn j d' + q_ch, h1⟩ = vOut i ⟨prefOut i d + q_ch, h2⟩ := by
    intro i d j d' hlo hli heid q_ch hq h1 h2
    obtain ⟨j0, d0', hli0, heid0, hlen0⟩ := hV4 i d hlo
    have hjdeq : j = j0 ∧ d' = d0' := hV2 j d' j0 d0' hli hli0 (heid.trans heid0.symm)
    rcases hjdeq with ⟨rfl, rfl⟩
    have hlt : prefIn j d' + q_ch < ∑ d'' : Fin D_in, lenIn j d'' := by
      have := prefSum_add_le (lenIn j) d'; dsimp only [prefIn]; omega
    dsimp only [vIn]; rw [dif_pos hlt]
    have hrun := prefSum_exists_run (lenIn j) hlt
    have hsp1 := Classical.choose_spec hrun
    have hd'eq : Classical.choose hrun = d' :=
      prefSum_run_unique (lenIn j) hsp1.1 hsp1.2 (Nat.le_add_right _ _) (by dsimp only [prefIn]; omega)
    have hsp2 := Classical.choose_spec (Classical.choose_spec (hV5 j (Classical.choose hrun) (by omega)))
    have hideq : Classical.choose (hV5 j (Classical.choose hrun) (by omega)) = i ∧
        Classical.choose (Classical.choose_spec (hV5 j (Classical.choose hrun) (by omega))) = d :=
      hV1 _ _ i d hsp2.1 hlo (hsp2.2.1.trans (by rw [hd'eq, heid]))
    have hvOut_congr : ∀ {i₁ i₂ : Fin S_src} (hi : i₁ = i₂)
        {p₁ : Fin (cap_src i₁)} {p₂ : Fin (cap_src i₂)} (hp : p₁.1 = p₂.1),
        vOut i₁ p₁ = vOut i₂ p₂ := by
      intro i₁ i₂ hi p₁ p₂ hp; subst hi; congr 1; exact Fin.ext hp
    exact hvOut_congr hideq.1 (by
      dsimp only
      exact congrArg₂ (· + ·) (congrArg₂ prefOut hideq.1 hideq.2)
        (by have h := congrArg (prefIn j) hd'eq; omega))
  -- Verify `vDst0` formula on every `(j, r_d, q_d)`
  have hvDst_eq : ∀ (j : Fin S_dst) (r_d : Fin R_in) (q_d : ℕ) (hq : q_d < dstRunLen j r_d)
      (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefDst j r_d + q_d < cap_dst j),
      vDst0 j ⟨dstRunOutOff j r_d + q_d, h1⟩ = vIn j ⟨prefDst j r_d + q_d, h2⟩ := by
    intro j r_d q_d hq h1 h2
    have hlt : dstRunOutOff j r_d + q_d < totDst j := by
      have := (hV6 j).2.2.1 r_d q_d hq; have := (hV6 j).1; dsimp only [totDst]; omega
    dsimp only [vDst0]; rw [dif_pos hlt]
    have hsp := Classical.choose_spec (Classical.choose_spec
      (fin_pigeonhole_surj (dstRunLen j) (dstRunOutOff j) (hV6 j).1 (hV6 j).2.2.1 (hV6 j).2.2.2
        (dstRunOutOff j r_d + q_d) (by rw [← (hV6 j).1]; exact hlt)))
    obtain ⟨hr, hqe⟩ := (hV6 j).2.2.2 _ r_d _ q_d hsp.1 hq hsp.2
    congr 1; exact Fin.ext (by dsimp only; exact congrArg₂ (· + ·) (congrArg (prefDst j) hr) hqe)
  refine ⟨vDst0, ⟨?_, ?_⟩, ?_⟩
  · intro j pos hnot; dsimp only [vDst0]; rw [dif_neg hnot]
  · intro i r_s q_s hqs d hpoa hpob j d' hli heid r_d q_d hqd hmid
    have h1 : dstRunOutOff j r_d + q_d < cap_dst j :=
      lt_of_lt_of_le ((hV6 j).2.2.1 r_d q_d hqd) (hV6 j).2.1
    have h2 : prefSrc i r_s + q_s < cap_src i := by
      have := prefSum_add_le (srcRunLen i) r_s; have := (hV3 i).1; have := (hV3 i).2.1
      dsimp only [prefSrc]; omega
    have h3 : prefDst j r_d + q_d < cap_dst j := by
      have := prefSum_add_le (dstRunLen j) r_d; have := (hV6 j).1; have := (hV6 j).2.1
      dsimp only [prefDst]; omega
    have h4 : srcRunDstOff i r_s + q_s < cap_src i :=
      lt_of_lt_of_le ((hV3 i).2.2.1 r_s q_s hqs) (hV3 i).2.1
    refine ⟨h1, h2, ?_⟩
    rw [hvDst_eq j r_d q_d hqd h1 h3]
    have hfin1 : (⟨prefDst j r_d + q_d, h3⟩ : Fin (cap_dst j)) =
        ⟨prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d), by rw [← hmid]; exact h3⟩ :=
      Fin.ext hmid
    have htmp : prefOut i d + (srcRunDstOff i r_s + q_s - prefOut i d) = srcRunDstOff i r_s + q_s := by omega
    rw [hfin1, hvIn_eq i d j d' (by omega) hli heid (srcRunDstOff i r_s + q_s - prefOut i d) (by omega)
      (by rw [← hmid]; exact h3) (by omega)]
    have hfin2 : (⟨prefOut i d + (srcRunDstOff i r_s + q_s - prefOut i d), by omega⟩ : Fin (cap_src i)) =
        ⟨srcRunDstOff i r_s + q_s, h4⟩ := Fin.ext htmp
    rw [hfin2, hvOut_eq i r_s q_s hqs h4 h2]
  · rintro vDst ⟨hzero, hmatch⟩
    funext j pos
    by_cases hlt : pos.1 < totDst j
    · obtain ⟨r_d, q_d, hqd, hpos_eq⟩ := fin_pigeonhole_surj (dstRunLen j) (dstRunOutOff j)
        (hV6 j).1 (hV6 j).2.2.1 (hV6 j).2.2.2 pos.1 (by rw [← (hV6 j).1]; exact hlt)
      have hmid_lt : prefDst j r_d + q_d < ∑ d : Fin D_in, lenIn j d := by
        have := prefSum_add_le (dstRunLen j) r_d; have := (hV6 j).1; dsimp only [prefDst]; omega
      obtain ⟨d', hd'a, hd'b⟩ := prefSum_exists_run (lenIn j) hmid_lt
      obtain ⟨i, d, hlo, heid, hlen⟩ := hV5 j d' (by omega)
      let q_ch := prefDst j r_d + q_d - prefIn j d'
      have hms_lt : prefOut i d + q_ch < ∑ d'' : Fin D_out, lenOut i d'' := by
        have := prefSum_add_le (lenOut i) d; dsimp only [prefOut, prefIn, q_ch] at *; omega
      obtain ⟨r_s, q_s, hqs, hsrc_eq⟩ := fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i)
        (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2 (prefOut i d + q_ch) hms_lt
      obtain ⟨h1, h2, hv1⟩ := hmatch i r_s q_s hqs d
        (by rw [hsrc_eq]; exact Nat.le_add_right _ _)
        (by rw [hsrc_eq]; dsimp only [q_ch, prefIn] at *; omega)
        j d' (by omega) heid.symm r_d q_d hqd (by rw [hsrc_eq]; dsimp only [q_ch, prefIn] at *; omega)
      have hp : pos = ⟨dstRunOutOff j r_d + q_d, h1⟩ := Fin.ext hpos_eq.symm
      rw [hp, hv1]
      have h3 : prefDst j r_d + q_d < cap_dst j := lt_of_lt_of_le hmid_lt (hV6 j).2.1
      have h4 : srcRunDstOff i r_s + q_s < cap_src i := lt_of_lt_of_le ((hV3 i).2.2.1 r_s q_s hqs) (hV3 i).2.1
      rw [hvDst_eq j r_d q_d hqd h1 h3]
      have hfin1 : (⟨prefDst j r_d + q_d, h3⟩ : Fin (cap_dst j)) =
          ⟨prefIn j d' + q_ch, by dsimp only [q_ch, prefIn] at *; omega⟩ :=
        Fin.ext (by dsimp only [q_ch, prefIn] at *; omega)
      rw [hfin1, hvIn_eq i d j d' hlo (by omega) heid.symm q_ch (by dsimp only [q_ch, prefIn] at *; omega)
        (by dsimp only [q_ch, prefIn] at *; omega) (by rw [← hsrc_eq]; exact h4)]
      have hfin2 : (⟨prefOut i d + q_ch, by rw [← hsrc_eq]; exact h4⟩ : Fin (cap_src i)) =
          ⟨srcRunDstOff i r_s + q_s, h4⟩ := Fin.ext hsrc_eq.symm
      rw [hfin2, hvOut_eq i r_s q_s hqs h4 h2]
    · rw [hzero j pos hlt]; dsimp only [vDst0]; rw [dif_neg hlt]

private inductive StageVar (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (B_s_out B_s_in B_pos : ℕ) where
  | vActOut (i : Fin S_src) (pos : Fin (cap_src i))
  | vStrOut (i : Fin S_src) (pos : Fin (cap_src i)) (b : Fin B_s_out)
  | vOffOut (i : Fin S_src) (pos : Fin (cap_src i)) (b : Fin B_pos)
  | vValOut (i : Fin S_src) (pos : Fin (cap_src i))
  | vActIn (j : Fin S_dst) (pos : Fin (cap_dst j))
  | vStrIn (j : Fin S_dst) (pos : Fin (cap_dst j)) (b : Fin B_s_in)
  | vOffIn (j : Fin S_dst) (pos : Fin (cap_dst j)) (b : Fin B_pos)
  | vValIn (j : Fin S_dst) (pos : Fin (cap_dst j))
  deriving DecidableEq

private instance instFintypeStageVar (S_src S_dst : ℕ)
    (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ) (B_s_out B_s_in B_pos : ℕ) :
    Fintype (StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) :=
  Fintype.ofEquiv
    ((Σ i : Fin S_src, Fin (cap_src i)) ⊕
     (Σ i : Fin S_src, Fin (cap_src i) × Fin B_s_out) ⊕
     (Σ i : Fin S_src, Fin (cap_src i) × Fin B_pos) ⊕
     (Σ i : Fin S_src, Fin (cap_src i)) ⊕
     (Σ j : Fin S_dst, Fin (cap_dst j)) ⊕
     (Σ j : Fin S_dst, Fin (cap_dst j) × Fin B_s_in) ⊕
     (Σ j : Fin S_dst, Fin (cap_dst j) × Fin B_pos) ⊕
     (Σ j : Fin S_dst, Fin (cap_dst j)))
    { toFun := fun
        | Sum.inl ⟨i, p⟩ => .vActOut i p
        | Sum.inr (Sum.inl ⟨i, p, b⟩) => .vStrOut i p b
        | Sum.inr (Sum.inr (Sum.inl ⟨i, p, b⟩)) => .vOffOut i p b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, p⟩))) => .vValOut i p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩)))) => .vActIn j p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩))))) => .vStrIn j p b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩)))))) => .vOffIn j p b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, p⟩)))))) => .vValIn j p
      invFun := fun
        | .vActOut i p => Sum.inl ⟨i, p⟩
        | .vStrOut i p b => Sum.inr (Sum.inl ⟨i, p, b⟩)
        | .vOffOut i p b => Sum.inr (Sum.inr (Sum.inl ⟨i, p, b⟩))
        | .vValOut i p => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, p⟩)))
        | .vActIn j p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))))
        | .vStrIn j p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩)))))
        | .vOffIn j p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩))))))
        | .vValIn j p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, p⟩))))))
      left_inv := fun x => by
        rcases x with ⟨i, p⟩ | ⟨i, p, b⟩ | ⟨i, p, b⟩ | ⟨i, p⟩ | ⟨j, p⟩ | ⟨j, p, b⟩ | ⟨j, p, b⟩ | ⟨j, p⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private lemma card_stageVar (S_src S_dst : ℕ)
    (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ) (B_s_out B_s_in B_pos : ℕ) :
    Fintype.card (StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      (∑ i : Fin S_src, cap_src i * (2 + B_s_out + B_pos)) +
      (∑ j : Fin S_dst, cap_dst j * (2 + B_s_in + B_pos)) := by
  rw [Fintype.card_congr (show StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos ≃
      ((Σ i : Fin S_src, Fin (cap_src i)) ⊕
       (Σ i : Fin S_src, Fin (cap_src i) × Fin B_s_out) ⊕
       (Σ i : Fin S_src, Fin (cap_src i) × Fin B_pos) ⊕
       (Σ i : Fin S_src, Fin (cap_src i)) ⊕
       (Σ j : Fin S_dst, Fin (cap_dst j)) ⊕
       (Σ j : Fin S_dst, Fin (cap_dst j) × Fin B_s_in) ⊕
       (Σ j : Fin S_dst, Fin (cap_dst j) × Fin B_pos) ⊕
       (Σ j : Fin S_dst, Fin (cap_dst j))) from
    { toFun := fun
        | .vActOut i p => Sum.inl ⟨i, p⟩
        | .vStrOut i p b => Sum.inr (Sum.inl ⟨i, p, b⟩)
        | .vOffOut i p b => Sum.inr (Sum.inr (Sum.inl ⟨i, p, b⟩))
        | .vValOut i p => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, p⟩)))
        | .vActIn j p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩))))
        | .vStrIn j p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩)))))
        | .vOffIn j p b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩))))))
        | .vValIn j p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, p⟩))))))
      invFun := fun
        | Sum.inl ⟨i, p⟩ => .vActOut i p
        | Sum.inr (Sum.inl ⟨i, p, b⟩) => .vStrOut i p b
        | Sum.inr (Sum.inr (Sum.inl ⟨i, p, b⟩)) => .vOffOut i p b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, p⟩))) => .vValOut i p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p⟩)))) => .vActIn j p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩))))) => .vStrIn j p b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, p, b⟩)))))) => .vOffIn j p b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, p⟩)))))) => .vValIn j p
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨i, p⟩ | ⟨i, p, b⟩ | ⟨i, p, b⟩ | ⟨i, p⟩ | ⟨j, p⟩ | ⟨j, p, b⟩ | ⟨j, p, b⟩ | ⟨j, p⟩ <;> rfl })]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have h1 : (∑ i : Fin S_src, cap_src i * (2 + B_s_out + B_pos)) =
      (∑ i : Fin S_src, cap_src i) + (∑ i : Fin S_src, cap_src i * B_s_out) +
      (∑ i : Fin S_src, cap_src i * B_pos) + (∑ i : Fin S_src, cap_src i) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ j : Fin S_dst, cap_dst j * (2 + B_s_in + B_pos)) =
      (∑ j : Fin S_dst, cap_dst j) + (∑ j : Fin S_dst, cap_dst j * B_s_in) +
      (∑ j : Fin S_dst, cap_dst j * B_pos) + (∑ j : Fin S_dst, cap_dst j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]; ring

private inductive StageMod (S_src S_dst : ℕ) where
  | mSrcRoute (i : Fin S_src)
  | mTransport
  | mDstRoute (j : Fin S_dst)
  deriving DecidableEq

private instance instFintypeStageMod (S_src S_dst : ℕ) : Fintype (StageMod S_src S_dst) :=
  Fintype.ofEquiv (Fin S_src ⊕ Unit ⊕ Fin S_dst)
    { toFun := fun
        | Sum.inl i => .mSrcRoute i
        | Sum.inr (Sum.inl ()) => .mTransport
        | Sum.inr (Sum.inr j) => .mDstRoute j
      invFun := fun
        | .mSrcRoute i => Sum.inl i
        | .mTransport => Sum.inr (Sum.inl ())
        | .mDstRoute j => Sum.inr (Sum.inr j)
      left_inv := fun x => by rcases x with i | ⟨⟩ | j <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private lemma stageVar_vActOut_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {i₁ i₂ : Fin S_src} (hi : i₁ = i₂)
    {p₁ : Fin (cap_src i₁)} {p₂ : Fin (cap_src i₂)} (hp : p₁.1 = p₂.1) :
    (StageVar.vActOut i₁ p₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vActOut i₂ p₂ := by
  subst hi; congr 1; exact Fin.ext hp

private lemma stageVar_vStrOut_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {i₁ i₂ : Fin S_src} (hi : i₁ = i₂)
    {p₁ : Fin (cap_src i₁)} {p₂ : Fin (cap_src i₂)} (hp : p₁.1 = p₂.1)
    {b₁ b₂ : Fin B_s_out} (hb : b₁.1 = b₂.1) :
    (StageVar.vStrOut i₁ p₁ b₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vStrOut i₂ p₂ b₂ := by
  subst hi; congr 1; exact Fin.ext hp; exact Fin.ext hb

private lemma stageVar_vOffOut_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {i₁ i₂ : Fin S_src} (hi : i₁ = i₂)
    {p₁ : Fin (cap_src i₁)} {p₂ : Fin (cap_src i₂)} (hp : p₁.1 = p₂.1)
    {b₁ b₂ : Fin B_pos} (hb : b₁.1 = b₂.1) :
    (StageVar.vOffOut i₁ p₁ b₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vOffOut i₂ p₂ b₂ := by
  subst hi; congr 1; exact Fin.ext hp; exact Fin.ext hb

private lemma stageVar_vValOut_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {i₁ i₂ : Fin S_src} (hi : i₁ = i₂)
    {p₁ : Fin (cap_src i₁)} {p₂ : Fin (cap_src i₂)} (hp : p₁.1 = p₂.1) :
    (StageVar.vValOut i₁ p₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vValOut i₂ p₂ := by
  subst hi; congr 1; exact Fin.ext hp

private lemma stageVar_vActIn_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {j₁ j₂ : Fin S_dst} (hj : j₁ = j₂)
    {p₁ : Fin (cap_dst j₁)} {p₂ : Fin (cap_dst j₂)} (hp : p₁.1 = p₂.1) :
    (StageVar.vActIn j₁ p₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vActIn j₂ p₂ := by
  subst hj; congr 1; exact Fin.ext hp

private lemma stageVar_vStrIn_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {j₁ j₂ : Fin S_dst} (hj : j₁ = j₂)
    {p₁ : Fin (cap_dst j₁)} {p₂ : Fin (cap_dst j₂)} (hp : p₁.1 = p₂.1)
    {b₁ b₂ : Fin B_s_in} (hb : b₁.1 = b₂.1) :
    (StageVar.vStrIn j₁ p₁ b₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vStrIn j₂ p₂ b₂ := by
  subst hj; congr 1; exact Fin.ext hp; exact Fin.ext hb

private lemma stageVar_vOffIn_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {j₁ j₂ : Fin S_dst} (hj : j₁ = j₂)
    {p₁ : Fin (cap_dst j₁)} {p₂ : Fin (cap_dst j₂)} (hp : p₁.1 = p₂.1)
    {b₁ b₂ : Fin B_pos} (hb : b₁.1 = b₂.1) :
    (StageVar.vOffIn j₁ p₁ b₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vOffIn j₂ p₂ b₂ := by
  subst hj; congr 1; exact Fin.ext hp; exact Fin.ext hb

private lemma stageVar_vValIn_eq {S_src S_dst : ℕ} {cap_src : Fin S_src → ℕ} {cap_dst : Fin S_dst → ℕ}
    {B_s_out B_s_in B_pos : ℕ} {j₁ j₂ : Fin S_dst} (hj : j₁ = j₂)
    {p₁ : Fin (cap_dst j₁)} {p₂ : Fin (cap_dst j₂)} (hp : p₁.1 = p₂.1) :
    (StageVar.vValIn j₁ p₁ : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) =
      StageVar.vValIn j₂ p₂ := by
  subst hj; congr 1; exact Fin.ext hp

private lemma st_transport_wire_decode {K : Type} [Field K]
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (R_out R_in D_out D_in B_s_out B_s_in B_e B_pos : ℕ)
    (totBufSrc totPlanSrc totPlanDst totBufDst : ℕ)
    (totIn : ℕ) (htotIn : totIn = totBufSrc + totPlanSrc + totPlanDst + totBufDst)
    (srcPlanW dstPlanW : ℕ)
    (hsrcPW : srcPlanW = R_out * (2 * B_pos) + D_out * (B_e + B_pos))
    (hdstPW : dstPlanW = D_in * (B_e + B_pos) + R_in * (2 * B_pos))
    (hTotPS : totPlanSrc = S_src * srcPlanW)
    (hTotPD : totPlanDst = S_dst * dstPlanW)
    (bitRecOutW bitRecInW : ℕ)
    (hBO : bitRecOutW = 1 + B_s_out + B_pos + 1)
    (hBI : bitRecInW = 1 + B_s_in + B_pos + 1)
    (srcSlotW : Fin S_src → ℕ) (dstSlotW : Fin S_dst → ℕ)
    (hSSW : ∀ i, srcSlotW i = D_out * (B_e + B_pos) + cap_src i * bitRecOutW)
    (hDSW : ∀ j, dstSlotW j = D_in * (B_e + B_pos) + cap_dst j * bitRecInW)
    (srcOff : Fin S_src → ℕ) (dstOff : Fin S_dst → ℕ)
    (hSO : ∀ i, srcOff i = ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i')
    (hDO : ∀ j, dstOff j = ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j')
    (totSrcW totDstW : ℕ)
    (hTSW : totSrcW = ∑ i : Fin S_src, srcSlotW i)
    (hTDW : totDstW = ∑ j : Fin S_dst, dstSlotW j)
    (assign : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool)
    (x : Fin totIn → Bool) :
    let wireTr : Fin (totSrcW + totDstW) →
        StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos ⊕ Fin totIn := fun p =>
      if hp : p.1 < totSrcW then
        have hrun := prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hp)
        let i := Classical.choose hrun
        have hi := Classical.choose_spec hrun
        let rem := p.1 - srcOff i
        if h1 : rem < D_out * (B_e + B_pos) then
          Sum.inr ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + rem, by
            have hm : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hm; omega⟩
        else
          let rem2 := rem - D_out * (B_e + B_pos)
          let pos : Fin (cap_src i) := ⟨rem2 / bitRecOutW, by
            have hrem_lt : rem < srcSlotW i := by
              have hsoi := hSO i; dsimp only [i] at hsoi; rw [← hsoi] at hi; dsimp only [rem, i] at hi ⊢; omega
            have hlt : rem2 < cap_src i * bitRecOutW := by
              have := hSSW i; dsimp only [rem2]; omega
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩
          let off := rem2 % bitRecOutW
          if h2 : off = 0 then Sum.inl (.vActOut i pos)
          else if h3 : off < 1 + B_s_out then Sum.inl (.vStrOut i pos ⟨off - 1, by omega⟩)
          else if h4 : off < 1 + B_s_out + B_pos then Sum.inl (.vOffOut i pos ⟨off - 1 - B_s_out, by omega⟩)
          else Sum.inl (.vValOut i pos)
      else
        have hrun := prefSum_exists_run dstSlotW (pos := p.1 - totSrcW) (by have := p.2; rw [← hTDW]; omega)
        let j := Classical.choose hrun
        have hj := Classical.choose_spec hrun
        let rem := p.1 - totSrcW - dstOff j
        if h1 : rem < D_in * (B_e + B_pos) then
          Sum.inr ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + rem, by
            have hm : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hm; omega⟩
        else
          let rem2 := rem - D_in * (B_e + B_pos)
          let pos : Fin (cap_dst j) := ⟨rem2 / bitRecInW, by
            have hrem_lt : rem < dstSlotW j := by
              have hdoj := hDO j; dsimp only [j] at hdoj; rw [← hdoj] at hj; dsimp only [rem, j] at hj ⊢; omega
            have hlt : rem2 < cap_dst j * bitRecInW := by
              have := hDSW j; dsimp only [rem2]; omega
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩
          let off := rem2 % bitRecInW
          if h2 : off = 0 then Sum.inl (.vActIn j pos)
          else if h3 : off < 1 + B_s_in then Sum.inl (.vStrIn j pos ⟨off - 1, by omega⟩)
          else if h4 : off < 1 + B_s_in + B_pos then Sum.inl (.vOffIn j pos ⟨off - 1 - B_s_in, by omega⟩)
          else Sum.inl (.vValIn j pos)
    let trIn := fun p : Fin (totSrcW + totDstW) => Sum.elim assign x (wireTr p)
    (∀ (i : Fin S_src) (d : Fin D_out) (b : Fin B_e)
        (h1 : srcOff i + d.1 * (B_e + B_pos) + b.1 < totSrcW + totDstW)
        (h2 : totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + b.1 < totIn),
        trIn ⟨srcOff i + d.1 * (B_e + B_pos) + b.1, h1⟩ =
          x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + b.1, h2⟩) ∧
    (∀ (i : Fin S_src) (d : Fin D_out) (b : Fin B_pos)
        (h1 : srcOff i + d.1 * (B_e + B_pos) + B_e + b.1 < totSrcW + totDstW)
        (h2 : totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + B_e + b.1 < totIn),
        trIn ⟨srcOff i + d.1 * (B_e + B_pos) + B_e + b.1, h1⟩ =
          x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + B_e + b.1, h2⟩) ∧
    (∀ (i : Fin S_src) (pos : Fin (cap_src i))
        (h1 : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW < totSrcW + totDstW),
        trIn ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW, h1⟩ = assign (.vActOut i pos)) ∧
    (∀ (i : Fin S_src) (pos : Fin (cap_src i)) (b : Fin B_s_out)
        (h1 : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1 < totSrcW + totDstW),
        trIn ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1, h1⟩ =
          assign (.vStrOut i pos b)) ∧
    (∀ (i : Fin S_src) (pos : Fin (cap_src i)) (b : Fin B_pos)
        (h1 : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1 < totSrcW + totDstW),
        trIn ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1, h1⟩ =
          assign (.vOffOut i pos b)) ∧
    (∀ (i : Fin S_src) (pos : Fin (cap_src i))
        (h1 : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos < totSrcW + totDstW),
        trIn ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos, h1⟩ =
          assign (.vValOut i pos)) ∧
    (∀ (j : Fin S_dst) (d : Fin D_in) (b : Fin B_e)
        (h1 : totSrcW + dstOff j + d.1 * (B_e + B_pos) + b.1 < totSrcW + totDstW)
        (h2 : totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + b.1 < totIn),
        trIn ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + b.1, h1⟩ =
          x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + b.1, h2⟩) ∧
    (∀ (j : Fin S_dst) (d : Fin D_in) (b : Fin B_pos)
        (h1 : totSrcW + dstOff j + d.1 * (B_e + B_pos) + B_e + b.1 < totSrcW + totDstW)
        (h2 : totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + B_e + b.1 < totIn),
        trIn ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + B_e + b.1, h1⟩ =
          x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + B_e + b.1, h2⟩) ∧
    (∀ (j : Fin S_dst) (pos : Fin (cap_dst j))
        (h1 : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW < totSrcW + totDstW),
        trIn ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW, h1⟩ = assign (.vActIn j pos)) ∧
    (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)) (b : Fin B_s_in)
        (h1 : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1 < totSrcW + totDstW),
        trIn ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1, h1⟩ =
          assign (.vStrIn j pos b)) ∧
    (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)) (b : Fin B_pos)
        (h1 : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1 < totSrcW + totDstW),
        trIn ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1, h1⟩ =
          assign (.vOffIn j pos b)) ∧
    (∀ (j : Fin S_dst) (pos : Fin (cap_dst j))
        (h1 : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos < totSrcW + totDstW),
        trIn ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos, h1⟩ =
          assign (.vValIn j pos)) := by
  intro wireTr trIn
  have hSrcRunEq : ∀ (i : Fin S_src) (off : ℕ) (hoff : off < srcSlotW i),
      let hp : srcOff i + off < totSrcW := by
        have := prefSum_add_le srcSlotW i; rw [hTSW, hSO i]; omega
      Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hp)) = i := by
    intro i off hoff hp
    have hsp := Classical.choose_spec (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hp))
    exact prefSum_run_unique srcSlotW hsp.1 hsp.2 (by rw [← hSO i]; omega) (by rw [← hSO i]; omega)
  have hDstRunEq : ∀ (j : Fin S_dst) (off : ℕ) (hoff : off < dstSlotW j),
      let hp : dstOff j + off < totDstW := by
        have := prefSum_add_le dstSlotW j; rw [hTDW, hDO j]; omega
      Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; exact hp)) = j := by
    intro j off hoff hp
    have hsp := Classical.choose_spec (prefSum_exists_run dstSlotW (by rw [← hTDW]; exact hp))
    exact prefSum_run_unique dstSlotW hsp.1 hsp.2 (by rw [← hDO j]; omega) (by rw [← hDO j]; omega)
  have hDstRunEq' : ∀ (j : Fin S_dst) (off : ℕ) (hoff : off < dstSlotW j)
      (h1 : totSrcW + dstOff j + off < totSrcW + totDstW),
      Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
        totSrcW + dstOff j + off - totSrcW < ∑ j', dstSlotW j')) = j := by
    intro j off hoff h1
    have hsp := Classical.choose_spec (prefSum_exists_run dstSlotW
      (by rw [← hTDW]; omega : totSrcW + dstOff j + off - totSrcW < ∑ j', dstSlotW j'))
    exact prefSum_run_unique dstSlotW hsp.1 hsp.2 (by rw [← hDO j]; omega) (by rw [← hDO j]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- edgeIdOut
    intro i d b h1 h2
    have hoff : d.1 * (B_e + B_pos) + b.1 < D_out * (B_e + B_pos) := by
      have hm : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; omega
    have hltS : srcOff i + d.1 * (B_e + B_pos) + b.1 < totSrcW := by
      have := prefSum_add_le srcSlotW i; have := hSSW i; rw [hTSW, hSO i]; omega
    dsimp only [trIn, wireTr]; rw [dif_pos hltS]
    have hi : Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS)) = i := by
      simpa [add_assoc] using hSrcRunEq i (d.1 * (B_e + B_pos) + b.1) (by rw [hSSW i]; omega)
    rw [dif_pos (by rw [hi]; omega)]
    dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; rw [hi]; omega)
  · -- lenOut
    intro i d b h1 h2
    have hoff : d.1 * (B_e + B_pos) + B_e + b.1 < D_out * (B_e + B_pos) := by
      have hm : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; omega
    have hltS : srcOff i + d.1 * (B_e + B_pos) + B_e + b.1 < totSrcW := by
      have := prefSum_add_le srcSlotW i; have := hSSW i; rw [hTSW, hSO i]; omega
    dsimp only [trIn, wireTr]; rw [dif_pos hltS]
    have hi : Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS)) = i := by
      simpa [add_assoc] using hSrcRunEq i (d.1 * (B_e + B_pos) + B_e + b.1) (by rw [hSSW i]; omega)
    rw [dif_pos (by rw [hi]; omega)]
    dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; rw [hi]; omega)
  · -- actBitOut
    intro i pos h1
    have hoff : D_out * (B_e + B_pos) + pos.1 * bitRecOutW < srcSlotW i := by
      have hm : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hSSW i]; omega
    have hltS : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW < totSrcW := by
      have := prefSum_add_le srcSlotW i; rw [hTSW, hSO i]; omega
    dsimp only [trIn, wireTr]; rw [dif_pos hltS]
    have hi : Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS)) = i := by
      simpa [add_assoc] using hSrcRunEq i (D_out * (B_e + B_pos) + pos.1 * bitRecOutW) hoff
    have hrem : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW -
        srcOff (Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS))) -
        D_out * (B_e + B_pos) = pos.1 * bitRecOutW := by rw [hi]; omega
    rw [dif_neg (by rw [hi]; omega), dif_pos (by rw [hrem, Nat.mul_mod_left])]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vActOut_eq hi (by dsimp only; rw [hrem, Nat.mul_div_cancel _ (by omega)]))
  · -- strBitOut
    intro i pos b h1
    have hoff : D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1 < srcSlotW i := by
      have hm : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hSSW i]; omega
    have hltS : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1 < totSrcW := by
      have := prefSum_add_le srcSlotW i; rw [hTSW, hSO i]; omega
    dsimp only [trIn, wireTr]; rw [dif_pos hltS]
    have hi : Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS)) = i := by
      simpa [add_assoc] using hSrcRunEq i (D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1) hoff
    have hrem : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1 -
        srcOff (Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS))) -
        D_out * (B_e + B_pos) = (1 + b.1) + pos.1 * bitRecOutW := by rw [hi]; omega
    have hmod : ((1 + b.1) + pos.1 * bitRecOutW) % bitRecOutW = 1 + b.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((1 + b.1) + pos.1 * bitRecOutW) / bitRecOutW = pos.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [dif_neg (by rw [hi]; omega), dif_neg (by rw [hrem, hmod]; omega),
      dif_pos (by rw [hrem, hmod]; omega)]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vStrOut_eq hi
      (by dsimp only; rw [hrem, hdiv]) (by dsimp only; rw [hrem, hmod]; omega))
  · -- offBitOut
    intro i pos b h1
    have hoff : D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1 < srcSlotW i := by
      have hm : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hSSW i]; omega
    have hltS : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1 < totSrcW := by
      have := prefSum_add_le srcSlotW i; rw [hTSW, hSO i]; omega
    dsimp only [trIn, wireTr]; rw [dif_pos hltS]
    have hi : Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS)) = i := by
      simpa [add_assoc] using hSrcRunEq i (D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1) hoff
    have hrem : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1 -
        srcOff (Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS))) -
        D_out * (B_e + B_pos) = (1 + B_s_out + b.1) + pos.1 * bitRecOutW := by rw [hi]; omega
    have hmod : ((1 + B_s_out + b.1) + pos.1 * bitRecOutW) % bitRecOutW = 1 + B_s_out + b.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((1 + B_s_out + b.1) + pos.1 * bitRecOutW) / bitRecOutW = pos.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [dif_neg (by rw [hi]; omega), dif_neg (by rw [hrem, hmod]; omega),
      dif_neg (by rw [hrem, hmod]; omega), dif_pos (by rw [hrem, hmod]; omega)]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vOffOut_eq hi
      (by dsimp only; rw [hrem, hdiv])
      (by dsimp only; have h := congrArg (· % bitRecOutW) hrem; rw [hmod] at h; omega))
  · -- valBitOut
    intro i pos h1
    have hoff : D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos < srcSlotW i := by
      have hm : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hSSW i]; omega
    have hltS : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos < totSrcW := by
      have := prefSum_add_le srcSlotW i; rw [hTSW, hSO i]; omega
    dsimp only [trIn, wireTr]; rw [dif_pos hltS]
    have hi : Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS)) = i := by
      simpa [add_assoc] using hSrcRunEq i (D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos) hoff
    have hrem : srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos -
        srcOff (Classical.choose (prefSum_exists_run srcSlotW (by rw [← hTSW]; exact hltS))) -
        D_out * (B_e + B_pos) = (1 + B_s_out + B_pos) + pos.1 * bitRecOutW := by rw [hi]; omega
    have hmod : ((1 + B_s_out + B_pos) + pos.1 * bitRecOutW) % bitRecOutW = 1 + B_s_out + B_pos := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((1 + B_s_out + B_pos) + pos.1 * bitRecOutW) / bitRecOutW = pos.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [dif_neg (by rw [hi]; omega), dif_neg (by rw [hrem, hmod]; omega),
      dif_neg (by rw [hrem, hmod]; omega), dif_neg (by rw [hrem, hmod]; omega)]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vValOut_eq hi (by dsimp only; rw [hrem, hdiv]))
  · -- edgeIdIn
    intro j d b h1 h2
    have hoff : d.1 * (B_e + B_pos) + b.1 < D_in * (B_e + B_pos) := by
      have hm : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; omega
    dsimp only [trIn, wireTr]; rw [dif_neg (by omega)]
    have hj : Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
        totSrcW + dstOff j + d.1 * (B_e + B_pos) + b.1 - totSrcW < ∑ j', dstSlotW j')) = j := by
      simpa [add_assoc] using hDstRunEq' j (d.1 * (B_e + B_pos) + b.1) (by rw [hDSW j]; omega)
        (by simpa [add_assoc] using h1)
    rw [dif_pos (by rw [hj]; omega)]
    dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; rw [hj]; omega)
  · -- lenIn
    intro j d b h1 h2
    have hoff : d.1 * (B_e + B_pos) + B_e + b.1 < D_in * (B_e + B_pos) := by
      have hm : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; omega
    dsimp only [trIn, wireTr]; rw [dif_neg (by omega)]
    have hj : Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
        totSrcW + dstOff j + d.1 * (B_e + B_pos) + B_e + b.1 - totSrcW < ∑ j', dstSlotW j')) = j := by
      simpa [add_assoc] using hDstRunEq' j (d.1 * (B_e + B_pos) + B_e + b.1) (by rw [hDSW j]; omega)
        (by simpa [add_assoc] using h1)
    rw [dif_pos (by rw [hj]; omega)]
    dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; rw [hj]; omega)
  · -- actBitIn
    intro j pos h1
    have hoff : D_in * (B_e + B_pos) + pos.1 * bitRecInW < dstSlotW j := by
      have hm : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hDSW j]; omega
    dsimp only [trIn, wireTr]; rw [dif_neg (by omega)]
    have hj : Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
        totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW - totSrcW < ∑ j', dstSlotW j')) = j := by
      simpa [add_assoc] using hDstRunEq' j (D_in * (B_e + B_pos) + pos.1 * bitRecInW) hoff
        (by simpa [add_assoc] using h1)
    have hrem : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW - totSrcW -
        dstOff (Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
          totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW - totSrcW < ∑ j', dstSlotW j'))) -
        D_in * (B_e + B_pos) = pos.1 * bitRecInW := by rw [hj]; omega
    rw [dif_neg (by rw [hj]; omega), dif_pos (by rw [hrem, Nat.mul_mod_left])]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vActIn_eq hj (by dsimp only; rw [hrem, Nat.mul_div_cancel _ (by omega)]))
  · -- strBitIn
    intro j pos b h1
    have hoff : D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1 < dstSlotW j := by
      have hm : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hDSW j]; omega
    dsimp only [trIn, wireTr]; rw [dif_neg (by omega)]
    have hj : Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
        totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1 - totSrcW < ∑ j', dstSlotW j')) = j := by
      simpa [add_assoc] using hDstRunEq' j (D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1) hoff
        (by simpa [add_assoc] using h1)
    have hrem : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1 - totSrcW -
        dstOff (Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
          totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1 - totSrcW < ∑ j', dstSlotW j'))) -
        D_in * (B_e + B_pos) = (1 + b.1) + pos.1 * bitRecInW := by rw [hj]; omega
    have hmod : ((1 + b.1) + pos.1 * bitRecInW) % bitRecInW = 1 + b.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((1 + b.1) + pos.1 * bitRecInW) / bitRecInW = pos.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [dif_neg (by rw [hj]; omega), dif_neg (by rw [hrem, hmod]; omega),
      dif_pos (by rw [hrem, hmod]; omega)]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vStrIn_eq hj
      (by dsimp only; rw [hrem, hdiv]) (by dsimp only; rw [hrem, hmod]; omega))
  · -- offBitIn
    intro j pos b h1
    have hoff : D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1 < dstSlotW j := by
      have hm : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hDSW j]; omega
    dsimp only [trIn, wireTr]; rw [dif_neg (by omega)]
    have hj : Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
        totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1 - totSrcW < ∑ j', dstSlotW j')) = j := by
      simpa [add_assoc] using hDstRunEq' j (D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1) hoff
        (by simpa [add_assoc] using h1)
    have hrem : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1 - totSrcW -
        dstOff (Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
          totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1 - totSrcW < ∑ j', dstSlotW j'))) -
        D_in * (B_e + B_pos) = (1 + B_s_in + b.1) + pos.1 * bitRecInW := by rw [hj]; omega
    have hmod : ((1 + B_s_in + b.1) + pos.1 * bitRecInW) % bitRecInW = 1 + B_s_in + b.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((1 + B_s_in + b.1) + pos.1 * bitRecInW) / bitRecInW = pos.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [dif_neg (by rw [hj]; omega), dif_neg (by rw [hrem, hmod]; omega),
      dif_neg (by rw [hrem, hmod]; omega), dif_pos (by rw [hrem, hmod]; omega)]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vOffIn_eq hj
      (by dsimp only; rw [hrem, hdiv])
      (by dsimp only; have h := congrArg (· % bitRecInW) hrem; rw [hmod] at h; omega))
  · -- valBitIn
    intro j pos h1
    have hoff : D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos < dstSlotW j := by
      have hm : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hm; rw [hDSW j]; omega
    dsimp only [trIn, wireTr]; rw [dif_neg (by omega)]
    have hj : Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
        totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos - totSrcW < ∑ j', dstSlotW j')) = j := by
      simpa [add_assoc] using hDstRunEq' j (D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos) hoff
        (by simpa [add_assoc] using h1)
    have hrem : totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos - totSrcW -
        dstOff (Classical.choose (prefSum_exists_run dstSlotW (by rw [← hTDW]; omega :
          totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos - totSrcW < ∑ j', dstSlotW j'))) -
        D_in * (B_e + B_pos) = (1 + B_s_in + B_pos) + pos.1 * bitRecInW := by rw [hj]; omega
    have hmod : ((1 + B_s_in + B_pos) + pos.1 * bitRecInW) % bitRecInW = 1 + B_s_in + B_pos := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : ((1 + B_s_in + B_pos) + pos.1 * bitRecInW) / bitRecInW = pos.1 := by
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [dif_neg (by rw [hj]; omega), dif_neg (by rw [hrem, hmod]; omega),
      dif_neg (by rw [hrem, hmod]; omega), dif_neg (by rw [hrem, hmod]; omega)]
    dsimp only [Sum.elim]
    exact congrArg assign (stageVar_vValIn_eq hj (by dsimp only; rw [hrem, hdiv]))

private lemma extStage_size_arith (C_tr C_rr : ℕ) (C_rt ζ : ℝ)
    (hCrt : 0 < C_rt)
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ)
    (totIn : ℕ) (M_st h_st : ℕ)
    (K_out : Fin S_src → ℕ) (K_in : Fin S_dst → ℕ)
    (k_src : Fin S_src → ℕ) (k_dst : Fin S_dst → ℕ)
    (k_chk_out : Fin S_src → ℕ) (k_chk_in : Fin S_dst → ℕ)
    (k_rr_src : Fin S_src → ℕ) (k_rr_dst : Fin S_dst → ℕ)
    (hKsrc : ∀ i, cap_src i ≤ 2 ^ k_src i)
    (hKchkOut : ∀ i, D_out ≤ 2 ^ k_chk_out i)
    (hKdst : ∀ j, cap_dst j ≤ 2 ^ k_dst j)
    (hKchkIn : ∀ j, D_in ≤ 2 ^ k_chk_in j)
    (trTot N_size : ℕ)
    (hTrS : (trTot : ℝ) ≤ (C_tr : ℝ) *
      (((∑ i : Fin S_src,
          (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
           2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
           (D_out + K_out i + 1) * (B_pos + 1) ^ 2) +
        ∑ j : Fin S_dst,
          (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
           2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
           (D_in + K_in j + 1) * (B_pos + 1) ^ 2) +
        (∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1)) +
         ∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1))) + 1 : ℕ) : ℝ) +
       C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ))
    (hN : N_size ≤ 3 * ((∑ i : Fin S_src, C_rr * 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 *
            (B_pos + k_rr_src i + 2)) +
          trTot +
          (∑ j : Fin S_dst, C_rr * 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 *
            (B_pos + k_rr_dst j + 2))) +
        ((∑ i : Fin S_src, cap_src i * (2 + B_s_out + B_pos)) +
         (∑ j : Fin S_dst, cap_dst j * (2 + B_s_in + B_pos))) + totIn) :
    (N_size : ℝ) ≤
      ((6 * C_tr + 3 * C_rr + 2 : ℕ) : ℝ) *
        (((∑ i : Fin S_src,
            (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
             2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
             (D_out + K_out i + 1) * (B_pos + 1) ^ 2 +
             2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
          ∑ j : Fin S_dst,
            (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
             2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
             (D_in + K_in j + 1) * (B_pos + 1) ^ 2 +
             2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) +
          totIn + 1 : ℕ) : ℝ) +
         C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  let S_tr := ∑ i : Fin S_src,
      (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
       2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
       (D_out + K_out i + 1) * (B_pos + 1) ^ 2) +
    ∑ j : Fin S_dst,
      (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
       2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
       (D_in + K_in j + 1) * (B_pos + 1) ^ 2)
  let S_rr := (∑ i : Fin S_src, 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
    (∑ j : Fin S_dst, 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2))
  let Big := S_tr + S_rr + totIn + 1
  have hBigEq : (∑ i : Fin S_src,
      (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
       2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
       (D_out + K_out i + 1) * (B_pos + 1) ^ 2 +
       2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
    ∑ j : Fin S_dst,
      (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
       2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
       (D_in + K_in j + 1) * (B_pos + 1) ^ 2 +
       2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) +
    totIn + 1) = Big := by
    dsimp only [Big, S_tr, S_rr]
    simp only [Finset.sum_add_distrib]; ring
  rw [hBigEq]
  have hInSrc : ∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1)) ≤
      ∑ i : Fin S_src,
        (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
         2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have ha : D_out * (B_e + B_pos) ≤ 2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) :=
      Nat.mul_le_mul (le_trans (hKchkOut i) (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) 2))) (by omega)
    have hb : cap_src i * (1 + B_s_out + B_pos + 1) ≤ 2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) :=
      Nat.mul_le_mul (le_trans (hKsrc i) (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) 2))) (by omega)
    omega
  have hInDst : ∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1)) ≤
      ∑ j : Fin S_dst,
        (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
         2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have ha : D_in * (B_e + B_pos) ≤ 2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) :=
      Nat.mul_le_mul (le_trans (hKchkIn j) (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) 2))) (by omega)
    have hb : cap_dst j * (1 + B_s_in + B_pos + 1) ≤ 2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) :=
      Nat.mul_le_mul (le_trans (hKdst j) (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) 2))) (by omega)
    omega
  have hStrIn : (∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1)) +
      ∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1))) ≤ S_tr := by
    have hle1 : (∑ i : Fin S_src,
          (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
           2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2))) ≤
        ∑ i : Fin S_src,
          (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
           2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
           (D_out + K_out i + 1) * (B_pos + 1) ^ 2) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
    have hle2 : (∑ j : Fin S_dst,
          (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
           2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2))) ≤
        ∑ j : Fin S_dst,
          (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
           2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
           (D_in + K_in j + 1) * (B_pos + 1) ^ 2) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
    dsimp only [S_tr]; omega
  have hCapVars : (∑ i : Fin S_src, cap_src i * (2 + B_s_out + B_pos)) +
      (∑ j : Fin S_dst, cap_dst j * (2 + B_s_in + B_pos)) ≤ S_tr := by
    have h1 : ∑ i : Fin S_src, cap_src i * (2 + B_s_out + B_pos) ≤
        ∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1)) :=
      Finset.sum_le_sum fun i _ => by
        have : 2 + B_s_out + B_pos = 1 + B_s_out + B_pos + 1 := by omega
        rw [this]; exact Nat.le_add_left _ _
    have h2 : ∑ j : Fin S_dst, cap_dst j * (2 + B_s_in + B_pos) ≤
        ∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1)) :=
      Finset.sum_le_sum fun j _ => by
        have : 2 + B_s_in + B_pos = 1 + B_s_in + B_pos + 1 := by omega
        rw [this]; exact Nat.le_add_left _ _
    omega
  have hRR : (∑ i : Fin S_src, C_rr * 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
      (∑ j : Fin S_dst, C_rr * 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) =
      C_rr * S_rr := by
    dsimp only [S_rr]
    rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  let W_rt : ℝ := C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ
  have hW_nonneg : 0 ≤ W_rt :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCrt) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hTrR : (trTot : ℝ) ≤ (C_tr : ℝ) * ((2 * Big : ℕ) : ℝ) + (C_tr : ℝ) * W_rt := by
    have hnat : S_tr + (∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1)) +
        ∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1))) + 1 ≤ 2 * Big := by
      dsimp only [Big]; omega
    have hnatR : ((S_tr + (∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1)) +
        ∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1))) + 1 : ℕ) : ℝ) ≤
        ((2 * Big : ℕ) : ℝ) := by exact_mod_cast hnat
    have hle := mul_le_mul_of_nonneg_left (add_le_add hnatR (le_refl W_rt)) (Nat.cast_nonneg C_tr)
    exact le_trans hTrS (le_trans hle (le_of_eq (mul_add _ _ _)))
  have hN_nat : N_size ≤ 3 * C_rr * S_rr + 3 * trTot + S_tr + totIn := by
    have h1 : (∑ i : Fin S_src, C_rr * 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
        trTot + (∑ j : Fin S_dst, C_rr * 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) =
        C_rr * S_rr + trTot := by omega
    rw [h1] at hN; linarith
  have hN_R : (N_size : ℝ) ≤ ((3 * C_rr * S_rr + S_tr + totIn : ℕ) : ℝ) + 3 * (trTot : ℝ) := by
    have h1 : (N_size : ℝ) ≤ ((3 * C_rr * S_rr + 3 * trTot + S_tr + totIn : ℕ) : ℝ) := by exact_mod_cast hN_nat
    push_cast at h1 ⊢; linarith
  have hRem : ((3 * C_rr * S_rr + S_tr + totIn : ℕ) : ℝ) ≤ ((3 * C_rr + 2 : ℕ) : ℝ) * (Big : ℝ) := by
    have hnat : 3 * C_rr * S_rr + S_tr + totIn ≤ (3 * C_rr + 2) * Big := by
      have hS1 : S_rr ≤ Big := by dsimp only [Big]; omega
      have hS2 : S_tr + totIn ≤ Big := by dsimp only [Big]; omega
      have h3 : 3 * C_rr * S_rr ≤ 3 * C_rr * Big := Nat.mul_le_mul_left _ hS1
      rw [Nat.add_mul]; omega
    exact_mod_cast hnat
  have hBig_nonneg : (0 : ℝ) ≤ (Big : ℝ) := Nat.cast_nonneg _
  have hCtr_nonneg : (0 : ℝ) ≤ (C_tr : ℝ) := Nat.cast_nonneg _
  have hCrr_nonneg : (0 : ℝ) ≤ (C_rr : ℝ) := Nat.cast_nonneg _
  push_cast at hN_R hTrR hRem ⊢
  have hWle : 3 * (C_tr : ℝ) * W_rt ≤ (6 * (C_tr : ℝ) + 3 * (C_rr : ℝ) + 2) * W_rt :=
    mul_le_mul_of_nonneg_right (by linarith) hW_nonneg
  have hBle : 3 * ((C_tr : ℝ) * (2 * (Big : ℝ))) + (3 * (C_rr : ℝ) + 2) * (Big : ℝ) =
      (6 * (C_tr : ℝ) + 3 * (C_rr : ℝ) + 2) * (Big : ℝ) := by ring
  have hWdef : C_rt * (M_st : ℝ) * ((B_e : ℝ) + 2 * (B_pos : ℝ) + (w_chk : ℝ) + 1) * (h_st : ℝ) ^ ζ = W_rt := by
    dsimp only [W_rt]; push_cast; rfl
  rw [mul_add, hWdef]
  linarith

private lemma decode_tr_eval {K : Type} [Field K]
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (D_out D_in B_s_out B_s_in B_e B_pos : ℕ)
    (N_tr : TensorNet K ((∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1))) +
      (∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1)))))
    (y : Fin ((∑ i : Fin S_src, (D_out * (B_e + B_pos) + cap_src i * (1 + B_s_out + B_pos + 1))) +
      (∑ j : Fin S_dst, (D_in * (B_e + B_pos) + cap_dst j * (1 + B_s_in + B_pos + 1)))) → Bool)
    (eO lO : Fin S_src → Fin D_out → ℕ)
    (aO : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
    (sO oO : ∀ i : Fin S_src, Fin (cap_src i) → ℕ)
    (vO : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
    (eI lI : Fin S_dst → Fin D_in → ℕ)
    (aI : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool)
    (sI oI : ∀ j : Fin S_dst, Fin (cap_dst j) → ℕ)
    (vI : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool)
    (hV1 : ∀ i₁ d₁ i₂ d₂, 0 < lO i₁ d₁ → 0 < lO i₂ d₂ → eO i₁ d₁ = eO i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) :
    let bitRecOutW := 1 + B_s_out + B_pos + 1
    let bitRecInW := 1 + B_s_in + B_pos + 1
    let srcSlotW (i : Fin S_src) := D_out * (B_e + B_pos) + cap_src i * bitRecOutW
    let dstSlotW (j : Fin S_dst) := D_in * (B_e + B_pos) + cap_dst j * bitRecInW
    let srcOff (i : Fin S_src) := ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i'
    let dstOff (j : Fin S_dst) := ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j'
    let totSrcW := ∑ i : Fin S_src, srcSlotW i
    let fEO (i : Fin S_src) (d : Fin D_out) := bitsToNat fun b : Fin B_e => y ⟨srcOff i + d.1 * (B_e + B_pos) + b.1, by
      have ho := prefSum_add_le srcSlotW i; have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [srcOff, srcSlotW, bitRecOutW] at ho ⊢; omega⟩
    let fLO (i : Fin S_src) (d : Fin D_out) := bitsToNat fun b : Fin B_pos => y ⟨srcOff i + d.1 * (B_e + B_pos) + B_e + b.1, by
      have ho := prefSum_add_le srcSlotW i; have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [srcOff, srcSlotW, bitRecOutW] at ho ⊢; omega⟩
    let fAO (i : Fin S_src) (pos : Fin (cap_src i)) := y ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW, by
      have ho := prefSum_add_le srcSlotW i; have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [srcOff, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
    let fSO (i : Fin S_src) (pos : Fin (cap_src i)) := bitsToNat fun b : Fin B_s_out =>
      y ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1, by
        have ho := prefSum_add_le srcSlotW i; have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [srcOff, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
    let fOO (i : Fin S_src) (pos : Fin (cap_src i)) := bitsToNat fun b : Fin B_pos =>
      y ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1, by
        have ho := prefSum_add_le srcSlotW i; have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [srcOff, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
    let fVO (i : Fin S_src) (pos : Fin (cap_src i)) :=
      y ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos, by
        have ho := prefSum_add_le srcSlotW i; have h1 := Nat.mul_le_mul_right bitRecOutW (by omega : pos.1 + 1 ≤ cap_src i)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [srcOff, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
    let fEI (j : Fin S_dst) (d : Fin D_in) := bitsToNat fun b : Fin B_e => y ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + b.1, by
      have ho := prefSum_add_le dstSlotW j; have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totSrcW, srcSlotW, bitRecOutW, dstOff, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let fLI (j : Fin S_dst) (d : Fin D_in) := bitsToNat fun b : Fin B_pos => y ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + B_e + b.1, by
      have ho := prefSum_add_le dstSlotW j; have h1 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totSrcW, srcSlotW, bitRecOutW, dstOff, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let fAI (j : Fin S_dst) (pos : Fin (cap_dst j)) := y ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW, by
      have ho := prefSum_add_le dstSlotW j; have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [totSrcW, srcSlotW, bitRecOutW, dstOff, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let fSI (j : Fin S_dst) (pos : Fin (cap_dst j)) := bitsToNat fun b : Fin B_s_in =>
      y ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1, by
        have ho := prefSum_add_le dstSlotW j; have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSrcW, srcSlotW, bitRecOutW, dstOff, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let fOI (j : Fin S_dst) (pos : Fin (cap_dst j)) := bitsToNat fun b : Fin B_pos =>
      y ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1, by
        have ho := prefSum_add_le dstSlotW j; have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSrcW, srcSlotW, bitRecOutW, dstOff, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let fVI (j : Fin S_dst) (pos : Fin (cap_dst j)) :=
      y ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos, by
        have ho := prefSum_add_le dstSlotW j; have h1 := Nat.mul_le_mul_right bitRecInW (by omega : pos.1 + 1 ≤ cap_dst j)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totSrcW, srcSlotW, bitRecOutW, dstOff, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
    let fpO (i : Fin S_src) (d : Fin D_out) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), fLO i d'
    let ftO (i : Fin S_src) := ∑ d : Fin D_out, fLO i d
    let fpI (j : Fin S_dst) (d : Fin D_in) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), fLI j d'
    let ftI (j : Fin S_dst) := ∑ d : Fin D_in, fLI j d
    ((∀ i₁ d₁ i₂ d₂, 0 < fLO i₁ d₁ → 0 < fLO i₂ d₂ → fEO i₁ d₁ = fEO i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
      N_tr.eval y =
        if (∀ i : Fin S_src, ftO i ≤ cap_src i ∧ ∀ pos : Fin (cap_src i),
              if pos.1 < ftO i then fAO i pos = true ∧
                ∃ d : Fin D_out, fpO i d ≤ pos.1 ∧ pos.1 < fpO i d + fLO i d ∧ fSO i pos = d.1 ∧ fOO i pos = pos.1 - fpO i d
              else fAO i pos = false ∧ fSO i pos = 0 ∧ fOO i pos = 0 ∧ fVO i pos = false) ∧
           (∀ j : Fin S_dst, ftI j ≤ cap_dst j ∧ ∀ pos : Fin (cap_dst j),
              if pos.1 < ftI j then fAI j pos = true ∧
                ∃ d : Fin D_in, fpI j d ≤ pos.1 ∧ pos.1 < fpI j d + fLI j d ∧ fSI j pos = d.1 ∧ fOI j pos = pos.1 - fpI j d
              else fAI j pos = false ∧ fSI j pos = 0 ∧ fOI j pos = 0 ∧ fVI j pos = false) ∧
           (∀ j₁ d₁ j₂ d₂, 0 < fLI j₁ d₁ → 0 < fLI j₂ d₂ → fEI j₁ d₁ = fEI j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
           (∀ i d, 0 < fLO i d → ∃ j d', 0 < fLI j d' ∧ fEI j d' = fEO i d ∧ fLI j d' = fLO i d ∧
              ∀ q : ℕ, q < fLO i d → ∃ (h1 : fpI j d' + q < cap_dst j) (h2 : fpO i d + q < cap_src i),
                fVI j ⟨fpI j d' + q, h1⟩ = fVO i ⟨fpO i d + q, h2⟩) ∧
           (∀ j d', 0 < fLI j d' → ∃ i d, 0 < fLO i d ∧ fEO i d = fEI j d' ∧ fLO i d = fLI j d')
        then 1 else 0) →
    (∀ i d, fEO i d = eO i d) → (∀ i d, fLO i d = lO i d) → (∀ i pos, fAO i pos = aO i pos) →
    (∀ i pos, fSO i pos = sO i pos) → (∀ i pos, fOO i pos = oO i pos) → (∀ i pos, fVO i pos = vO i pos) →
    (∀ j d, fEI j d = eI j d) → (∀ j d, fLI j d = lI j d) → (∀ j pos, fAI j pos = aI j pos) →
    (∀ j pos, fSI j pos = sI j pos) → (∀ j pos, fOI j pos = oI j pos) → (∀ j pos, fVI j pos = vI j pos) →
    let pO (i : Fin S_src) (d : Fin D_out) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lO i d'
    let tO (i : Fin S_src) := ∑ d : Fin D_out, lO i d
    let pI (j : Fin S_dst) (d : Fin D_in) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lI j d'
    let tI (j : Fin S_dst) := ∑ d : Fin D_in, lI j d
    N_tr.eval y =
      if (∀ i : Fin S_src, tO i ≤ cap_src i ∧ ∀ pos : Fin (cap_src i),
            if pos.1 < tO i then aO i pos = true ∧
              ∃ d : Fin D_out, pO i d ≤ pos.1 ∧ pos.1 < pO i d + lO i d ∧ sO i pos = d.1 ∧ oO i pos = pos.1 - pO i d
            else aO i pos = false ∧ sO i pos = 0 ∧ oO i pos = 0 ∧ vO i pos = false) ∧
         (∀ j : Fin S_dst, tI j ≤ cap_dst j ∧ ∀ pos : Fin (cap_dst j),
            if pos.1 < tI j then aI j pos = true ∧
              ∃ d : Fin D_in, pI j d ≤ pos.1 ∧ pos.1 < pI j d + lI j d ∧ sI j pos = d.1 ∧ oI j pos = pos.1 - pI j d
            else aI j pos = false ∧ sI j pos = 0 ∧ oI j pos = 0 ∧ vI j pos = false) ∧
         (∀ j₁ d₁ j₂ d₂, 0 < lI j₁ d₁ → 0 < lI j₂ d₂ → eI j₁ d₁ = eI j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
         (∀ i d, 0 < lO i d → ∃ j d', 0 < lI j d' ∧ eI j d' = eO i d ∧ lI j d' = lO i d ∧
            ∀ q : ℕ, q < lO i d → ∃ (h1 : pI j d' + q < cap_dst j) (h2 : pO i d + q < cap_src i),
              vI j ⟨pI j d' + q, h1⟩ = vO i ⟨pO i d + q, h2⟩) ∧
         (∀ j d', 0 < lI j d' → ∃ i d, 0 < lO i d ∧ eO i d = eI j d' ∧ lO i d = lI j d')
      then 1 else 0 := by
  intro bitRecOutW bitRecInW srcSlotW dstSlotW srcOff dstOff totSrcW
    fEO fLO fAO fSO fOO fVO fEI fLI fAI fSI fOI fVI fpO ftO fpI ftI
    hTrEy hEO hLO hAO hSO hOO hVO hEI hLI hAI hSI hOI hVI
  let P (xEO xLO : Fin S_src → Fin D_out → ℕ)
      (xAO : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
      (xSO xOO : ∀ i : Fin S_src, Fin (cap_src i) → ℕ)
      (xVO : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
      (xEI xLI : Fin S_dst → Fin D_in → ℕ)
      (xAI : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool)
      (xSI xOI : ∀ j : Fin S_dst, Fin (cap_dst j) → ℕ)
      (xVI : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool) : Prop :=
    let pO (i : Fin S_src) (d : Fin D_out) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), xLO i d'
    let tO (i : Fin S_src) := ∑ d : Fin D_out, xLO i d
    let pI (j : Fin S_dst) (d : Fin D_in) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), xLI j d'
    let tI (j : Fin S_dst) := ∑ d : Fin D_in, xLI j d
    (∀ i₁ d₁ i₂ d₂, 0 < xLO i₁ d₁ → 0 < xLO i₂ d₂ → xEO i₁ d₁ = xEO i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
    N_tr.eval y =
      if (∀ i : Fin S_src, tO i ≤ cap_src i ∧ ∀ pos : Fin (cap_src i),
            if pos.1 < tO i then xAO i pos = true ∧
              ∃ d : Fin D_out, pO i d ≤ pos.1 ∧ pos.1 < pO i d + xLO i d ∧ xSO i pos = d.1 ∧ xOO i pos = pos.1 - pO i d
            else xAO i pos = false ∧ xSO i pos = 0 ∧ xOO i pos = 0 ∧ xVO i pos = false) ∧
         (∀ j : Fin S_dst, tI j ≤ cap_dst j ∧ ∀ pos : Fin (cap_dst j),
            if pos.1 < tI j then xAI j pos = true ∧
              ∃ d : Fin D_in, pI j d ≤ pos.1 ∧ pos.1 < pI j d + xLI j d ∧ xSI j pos = d.1 ∧ xOI j pos = pos.1 - pI j d
            else xAI j pos = false ∧ xSI j pos = 0 ∧ xOI j pos = 0 ∧ xVI j pos = false) ∧
         (∀ j₁ d₁ j₂ d₂, 0 < xLI j₁ d₁ → 0 < xLI j₂ d₂ → xEI j₁ d₁ = xEI j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
         (∀ i d, 0 < xLO i d → ∃ j d', 0 < xLI j d' ∧ xEI j d' = xEO i d ∧ xLI j d' = xLO i d ∧
            ∀ q : ℕ, q < xLO i d → ∃ (h1 : pI j d' + q < cap_dst j) (h2 : pO i d + q < cap_src i),
              xVI j ⟨pI j d' + q, h1⟩ = xVO i ⟨pO i d + q, h2⟩) ∧
         (∀ j d', 0 < xLI j d' → ∃ i d, 0 < xLO i d ∧ xEO i d = xEI j d' ∧ xLO i d = xLI j d')
      then 1 else 0
  have hE : P fEO fLO fAO fSO fOO fVO fEI fLI fAI fSI fOI fVI := hTrEy
  rw [funext₂ hEO, funext₂ hLO, funext₂ hAO, funext₂ hSO, funext₂ hOO, funext₂ hVO,
      funext₂ hEI, funext₂ hLI, funext₂ hAI, funext₂ hSI, funext₂ hOI, funext₂ hVI] at hE
  exact hE hV1

private lemma decode_rr_eval {K : Type} [Field K] (R cap B_pos : ℕ)
    (N_rr : TensorNet K (R * (2 * B_pos) + 2 * cap + 2 * cap))
    (y : Fin (R * (2 * B_pos) + 2 * cap + 2 * cap) → Bool)
    (runLen runOff : Fin R → ℕ) (aIn vIn aOut vOut : Fin cap → Bool) :
    ∀ {T : ℕ}, (∑ r : Fin R, runLen r) = T → T ≤ cap →
      (∀ (r : Fin R) (q : ℕ), q < runLen r → runOff r + q < T) →
      (∀ (r₁ r₂ : Fin R) (q₁ q₂ : ℕ), q₁ < runLen r₁ → q₂ < runLen r₂ →
        runOff r₁ + q₁ = runOff r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂) →
      let fLen (r : Fin R) := bitsToNat fun b : Fin B_pos => y ⟨r.1 * (2 * B_pos) + b.1, by
        have h1 : (r.1 + 1) * (2 * B_pos) ≤ R * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let fDst (r : Fin R) := bitsToNat fun b : Fin B_pos => y ⟨r.1 * (2 * B_pos) + B_pos + b.1, by
        have h1 : (r.1 + 1) * (2 * B_pos) ≤ R * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      let fAI (pos : Fin cap) := y ⟨R * (2 * B_pos) + pos.1 * 2, by omega⟩
      let fVI (pos : Fin cap) := y ⟨R * (2 * B_pos) + pos.1 * 2 + 1, by omega⟩
      let fAO (pos : Fin cap) := y ⟨R * (2 * B_pos) + 2 * cap + pos.1 * 2, by omega⟩
      let fVO (pos : Fin cap) := y ⟨R * (2 * B_pos) + 2 * cap + pos.1 * 2 + 1, by omega⟩
      let fp (r : Fin R) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), fLen r'
      let ft := ∑ r : Fin R, fLen r
      (N_rr.eval y =
        if ft ≤ cap ∧
           (∀ pos : Fin cap, fAI pos = decide (pos.1 < ft)) ∧
           (∀ (r : Fin R) (q : ℕ), q < fLen r → fDst r + q < cap) ∧
           (∀ (r₁ r₂ : Fin R) (q₁ q₂ : ℕ), q₁ < fLen r₁ → q₂ < fLen r₂ →
             fDst r₁ + q₁ = fDst r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂) ∧
           (∀ pos : Fin cap, fAO pos = true ↔ ∃ r : Fin R, ∃ q : ℕ, q < fLen r ∧ fDst r + q = pos.1) ∧
           (∀ pos : Fin cap, fAO pos = false → fVO pos = false) ∧
           (∀ (r : Fin R) (q : ℕ), q < fLen r →
             ∃ (h1 : fDst r + q < cap) (h2 : fp r + q < cap),
               fVO ⟨fDst r + q, h1⟩ = fVI ⟨fp r + q, h2⟩)
        then 1 else 0) →
      (∀ r, fLen r = runLen r) → (∀ r, fDst r = runOff r) →
      (∀ pos, fAI pos = aIn pos) → (∀ pos, fVI pos = vIn pos) →
      (∀ pos, fAO pos = aOut pos) → (∀ pos, fVO pos = vOut pos) →
      let pref (r : Fin R) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), runLen r'
      N_rr.eval y =
        if (∀ pos : Fin cap, aIn pos = decide (pos.1 < ∑ r : Fin R, runLen r)) ∧
           (∀ pos : Fin cap, aOut pos = decide (pos.1 < T)) ∧
           (∀ pos : Fin cap, aOut pos = false → vOut pos = false) ∧
           (∀ (r : Fin R) (q : ℕ), q < runLen r →
             ∃ (h1 : runOff r + q < cap) (h2 : pref r + q < cap),
               vOut ⟨runOff r + q, h1⟩ = vIn ⟨pref r + q, h2⟩)
        then 1 else 0 := by
  intro T hSum hTle hRng hInj fLen fDst fAI fVI fAO fVO fp ft hEy hLen hDst hAI hVI hAO hVO
  let P (xLen xDst : Fin R → ℕ) (xAI xVI xAO xVO : Fin cap → Bool) : Prop :=
    let p (r : Fin R) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R => r'.1 < r.1), xLen r'
    let t := ∑ r : Fin R, xLen r
    N_rr.eval y =
      if t ≤ cap ∧
         (∀ pos : Fin cap, xAI pos = decide (pos.1 < t)) ∧
         (∀ (r : Fin R) (q : ℕ), q < xLen r → xDst r + q < cap) ∧
         (∀ (r₁ r₂ : Fin R) (q₁ q₂ : ℕ), q₁ < xLen r₁ → q₂ < xLen r₂ →
           xDst r₁ + q₁ = xDst r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂) ∧
         (∀ pos : Fin cap, xAO pos = true ↔ ∃ r : Fin R, ∃ q : ℕ, q < xLen r ∧ xDst r + q = pos.1) ∧
         (∀ pos : Fin cap, xAO pos = false → xVO pos = false) ∧
         (∀ (r : Fin R) (q : ℕ), q < xLen r →
           ∃ (h1 : xDst r + q < cap) (h2 : p r + q < cap),
             xVO ⟨xDst r + q, h1⟩ = xVI ⟨p r + q, h2⟩)
      then 1 else 0
  have hE : P fLen fDst fAI fVI fAO fVO := hEy
  rw [funext hLen, funext hDst, funext hAI, funext hVI, funext hAO, funext hVO] at hE
  rw [hE]; congr 1; apply propext
  have hExIff : ∀ pos : Fin cap,
      (∃ r : Fin R, ∃ q : ℕ, q < runLen r ∧ runOff r + q = pos.1) ↔ pos.1 < T := by
    intro pos; constructor
    · rintro ⟨r, q, hq, heq⟩; rw [← heq]; exact hRng r q hq
    · intro hlt; exact fin_pigeonhole_surj runLen runOff hSum hRng hInj pos.1 hlt
  constructor
  · rintro ⟨_, haI, _, _, haO, hpin, hv⟩
    refine ⟨haI, fun pos => ?_, hpin, hv⟩
    rw [Bool.eq_iff_iff, haO pos, hExIff pos]; simp
  · rintro ⟨haI, haO, hpin, hv⟩
    refine ⟨by omega, haI, fun r q hq => lt_of_lt_of_le (hRng r q hq) hTle, hInj,
      fun pos => by rw [haO pos, hExIff pos]; simp, hpin, hv⟩

private lemma extStage_eval_collapse {K : Type} [Field K]
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (R_out R_in D_out D_in B_s_out B_s_in B_pos : ℕ)
    (hBsOut : D_out ≤ 2 ^ B_s_out) (hBsIn : D_in ≤ 2 ^ B_s_in)
    (hBpSrc : ∀ i : Fin S_src, cap_src i < 2 ^ B_pos)
    (hBpDst : ∀ j : Fin S_dst, cap_dst j < 2 ^ B_pos)
    (actBufSrc valBufSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
    (srcRunLen srcRunDstOff : Fin S_src → Fin R_out → ℕ)
    (edgeIdOut lenOut : Fin S_src → Fin D_out → ℕ)
    (edgeIdIn lenIn : Fin S_dst → Fin D_in → ℕ)
    (dstRunLen dstRunOutOff : Fin S_dst → Fin R_in → ℕ)
    (actBufDst valBufDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool)
    (evalM : (StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool) → StageMod S_src S_dst → K) :
    let prefSrc (i : Fin S_src) (r : Fin R_out) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), srcRunLen i r'
    let totSrc (i : Fin S_src) := ∑ r : Fin R_out, srcRunLen i r
    let prefOut (i : Fin S_src) (d : Fin D_out) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
    let totLenOut (i : Fin S_src) := ∑ d : Fin D_out, lenOut i d
    let prefIn (j : Fin S_dst) (d : Fin D_in) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
    let totLenIn (j : Fin S_dst) := ∑ d : Fin D_in, lenIn j d
    let prefDst (j : Fin S_dst) (r : Fin R_in) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), dstRunLen j r'
    let totDst (j : Fin S_dst) := ∑ r : Fin R_in, dstRunLen j r
    (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ → edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
    (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ → edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) →
    (∀ i : Fin S_src, totSrc i = totLenOut i ∧ totLenOut i ≤ cap_src i ∧
      (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r → srcRunDstOff i r + q < totLenOut i) ∧
      (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < srcRunLen i r₁ → q₂ < srcRunLen i r₂ →
        srcRunDstOff i r₁ + q₁ = srcRunDstOff i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) →
    (∀ i d, 0 < lenOut i d → ∃ j d', 0 < lenIn j d' ∧ edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d) →
    (∀ j d', 0 < lenIn j d' → ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d') →
    (∀ j : Fin S_dst, totDst j = totLenIn j ∧ totLenIn j ≤ cap_dst j ∧
      (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r → dstRunOutOff j r + q < totLenIn j) ∧
      (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < dstRunLen j r₁ → q₂ < dstRunLen j r₂ →
        dstRunOutOff j r₁ + q₁ = dstRunOutOff j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) →
    (∀ assign (i : Fin S_src), evalM assign (.mSrcRoute i) =
      if (∀ pos : Fin (cap_src i), actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
         (∀ pos : Fin (cap_src i), assign (.vActOut i pos) = decide (pos.1 < totLenOut i)) ∧
         (∀ pos : Fin (cap_src i), assign (.vActOut i pos) = false → assign (.vValOut i pos) = false) ∧
         (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r →
           ∃ (h1 : srcRunDstOff i r + q < cap_src i) (h2 : prefSrc i r + q < cap_src i),
             assign (.vValOut i ⟨srcRunDstOff i r + q, h1⟩) = valBufSrc i ⟨prefSrc i r + q, h2⟩)
      then 1 else 0) →
    (∀ assign (j : Fin S_dst), evalM assign (.mDstRoute j) =
      if (∀ pos : Fin (cap_dst j), assign (.vActIn j pos) = decide (pos.1 < totDst j)) ∧
         (∀ pos : Fin (cap_dst j), actBufDst j pos = decide (pos.1 < totDst j)) ∧
         (∀ pos : Fin (cap_dst j), actBufDst j pos = false → valBufDst j pos = false) ∧
         (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r →
           ∃ (h1 : dstRunOutOff j r + q < cap_dst j) (h2 : prefDst j r + q < cap_dst j),
             valBufDst j ⟨dstRunOutOff j r + q, h1⟩ = assign (.vValIn j ⟨prefDst j r + q, h2⟩))
      then 1 else 0) →
    (∀ assign, evalM assign .mTransport =
      if (∀ i : Fin S_src, totLenOut i ≤ cap_src i ∧ ∀ pos : Fin (cap_src i),
            if pos.1 < totLenOut i then
              assign (.vActOut i pos) = true ∧
              ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
                bitsToNat (fun b => assign (.vStrOut i pos b)) = d.1 ∧
                bitsToNat (fun b => assign (.vOffOut i pos b)) = pos.1 - prefOut i d
            else
              assign (.vActOut i pos) = false ∧
              bitsToNat (fun b => assign (.vStrOut i pos b)) = 0 ∧
              bitsToNat (fun b => assign (.vOffOut i pos b)) = 0 ∧
              assign (.vValOut i pos) = false) ∧
         (∀ j : Fin S_dst, totLenIn j ≤ cap_dst j ∧ ∀ pos : Fin (cap_dst j),
            if pos.1 < totLenIn j then
              assign (.vActIn j pos) = true ∧
              ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
                bitsToNat (fun b => assign (.vStrIn j pos b)) = d.1 ∧
                bitsToNat (fun b => assign (.vOffIn j pos b)) = pos.1 - prefIn j d
            else
              assign (.vActIn j pos) = false ∧
              bitsToNat (fun b => assign (.vStrIn j pos b)) = 0 ∧
              bitsToNat (fun b => assign (.vOffIn j pos b)) = 0 ∧
              assign (.vValIn j pos) = false) ∧
         (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
            edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
         (∀ i d, 0 < lenOut i d →
            ∃ j d', 0 < lenIn j d' ∧
              edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
              ∀ q : ℕ, q < lenOut i d →
                ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
                  assign (.vValIn j ⟨prefIn j d' + q, h1⟩) =
                    assign (.vValOut i ⟨prefOut i d + q, h2⟩)) ∧
         (∀ j d', 0 < lenIn j d' →
            ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
      then 1 else 0) →
    (∑ assign : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool,
        ∏ m : StageMod S_src S_dst, evalM assign m) =
      if (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
         (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
         ((∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → valBufDst j pos = false) ∧
          (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
            ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
              srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
            ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
            ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
              prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
            ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
              valBufDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = valBufSrc i ⟨prefSrc i r_s + q_s, h2⟩))
      then 1 else 0 := by
  intro prefSrc totSrc prefOut totLenOut prefIn totLenIn prefDst totDst
    hV1 hV2 hV3 hV4 hV5 hV6 heSrc heDst heTr
  let vOut0 : ∀ i : Fin S_src, Fin (cap_src i) → Bool := fun i pos =>
    if h : pos.1 < totLenOut i then
      have hsurj := fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i)
        (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2 pos.1 h
      let r := Classical.choose hsurj
      let q := Classical.choose (Classical.choose_spec hsurj)
      have hq : q < srcRunLen i r := (Classical.choose_spec (Classical.choose_spec hsurj)).1
      valBufSrc i ⟨prefSrc i r + q, by
        have := prefSum_add_le (srcRunLen i) r; have h3a := (hV3 i).1; have h3b := (hV3 i).2.1
        dsimp only [prefSrc, totSrc, totLenOut, r, q] at hq h3a h3b this ⊢; omega⟩
    else false
  let vIn0 : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool := fun j pos =>
    if h : pos.1 < totLenIn j then
      have hrun := prefSum_exists_run (lenIn j) h
      let d' := Classical.choose hrun
      have hd'_spec := Classical.choose_spec hrun
      have hsrc_ex := hV5 j d' (by dsimp only [d'] at hd'_spec ⊢; omega)
      let i := Classical.choose hsrc_ex
      let d := Classical.choose (Classical.choose_spec hsrc_ex)
      have hid_spec := Classical.choose_spec (Classical.choose_spec hsrc_ex)
      vOut0 i ⟨prefOut i d + (pos.1 - prefIn j d'), by
        have := prefSum_add_le (lenOut i) d; have h3b := (hV3 i).2.1
        have hlenEq := hid_spec.2.2
        dsimp only [prefOut, prefIn, totLenOut, i, d, d'] at hd'_spec hlenEq this h3b ⊢; omega⟩
    else false
  let good : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool
    | .vActOut i pos => decide (pos.1 < totLenOut i)
    | .vStrOut i pos b =>
        if h : pos.1 < totLenOut i then
          natToBits B_s_out (Classical.choose (prefSum_exists_run (lenOut i) h)).1 b
        else false
    | .vOffOut i pos b =>
        if h : pos.1 < totLenOut i then
          natToBits B_pos (pos.1 - prefOut i (Classical.choose (prefSum_exists_run (lenOut i) h))) b
        else false
    | .vValOut i pos => vOut0 i pos
    | .vActIn j pos => decide (pos.1 < totLenIn j)
    | .vStrIn j pos b =>
        if h : pos.1 < totLenIn j then
          natToBits B_s_in (Classical.choose (prefSum_exists_run (lenIn j) h)).1 b
        else false
    | .vOffIn j pos b =>
        if h : pos.1 < totLenIn j then
          natToBits B_pos (pos.1 - prefIn j (Classical.choose (prefSum_exists_run (lenIn j) h))) b
        else false
    | .vValIn j pos => vIn0 j pos
  have hvOut0_eq : ∀ (i : Fin S_src) (r : Fin R_out) (q : ℕ) (hq : q < srcRunLen i r)
      (h1 : srcRunDstOff i r + q < cap_src i) (h2 : prefSrc i r + q < cap_src i),
      vOut0 i ⟨srcRunDstOff i r + q, h1⟩ = valBufSrc i ⟨prefSrc i r + q, h2⟩ := by
    intro i r q hq h1 h2
    have hlt : srcRunDstOff i r + q < totLenOut i := (hV3 i).2.2.1 r q hq
    dsimp only [vOut0]; rw [dif_pos hlt]
    have hsp := Classical.choose_spec (Classical.choose_spec
      (fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i) (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2
        (srcRunDstOff i r + q) hlt))
    obtain ⟨hr, hqe⟩ := (hV3 i).2.2.2 _ r _ q hsp.1 hq hsp.2
    congr 1; exact Fin.ext (by dsimp only; exact congrArg₂ (· + ·) (congrArg (prefSrc i) hr) hqe)
  have hvIn0_eq : ∀ (i : Fin S_src) (d : Fin D_out) (j : Fin S_dst) (d' : Fin D_in)
      (hlo : 0 < lenOut i d) (hli : 0 < lenIn j d') (heid : edgeIdIn j d' = edgeIdOut i d)
      (q : ℕ) (hq : q < lenOut i d)
      (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
      vIn0 j ⟨prefIn j d' + q, h1⟩ = vOut0 i ⟨prefOut i d + q, h2⟩ := by
    intro i d j d' hlo hli heid q hq h1 h2
    obtain ⟨j0, d0', hli0, heid0, hlen0⟩ := hV4 i d hlo
    obtain ⟨rfl, rfl⟩ := hV2 j d' j0 d0' hli hli0 (heid.trans heid0.symm)
    have hlt : prefIn j d' + q < totLenIn j := by
      have := prefSum_add_le (lenIn j) d'; dsimp only [prefIn, totLenIn]; omega
    dsimp only [vIn0]; rw [dif_pos hlt]
    have hrun := prefSum_exists_run (lenIn j) hlt
    have hsp1 := Classical.choose_spec hrun
    have hd'eq : Classical.choose hrun = d' :=
      prefSum_run_unique (lenIn j) hsp1.1 hsp1.2 (Nat.le_add_right _ _) (by dsimp only [prefIn]; omega)
    have hsp2 := Classical.choose_spec (Classical.choose_spec (hV5 j (Classical.choose hrun) (by omega)))
    have hideq : Classical.choose (hV5 j (Classical.choose hrun) (by omega)) = i ∧
        Classical.choose (Classical.choose_spec (hV5 j (Classical.choose hrun) (by omega))) = d :=
      hV1 _ _ i d hsp2.1 hlo (hsp2.2.1.trans (by rw [hd'eq, heid]))
    have hvOut0_congr : ∀ {i₁ i₂ : Fin S_src} (hi : i₁ = i₂)
        {p₁ : Fin (cap_src i₁)} {p₂ : Fin (cap_src i₂)} (hp : p₁.1 = p₂.1),
        vOut0 i₁ p₁ = vOut0 i₂ p₂ := by
      intro i₁ i₂ hi p₁ p₂ hp; subst hi; congr 1; exact Fin.ext hp
    exact hvOut0_congr hideq.1 (by
      dsimp only
      exact congrArg₂ (· + ·) (congrArg₂ prefOut hideq.1 hideq.2)
        (by have h := congrArg (prefIn j) hd'eq; omega))
  have hEvalMod : ∀ assign : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool,
      (∏ m : StageMod S_src S_dst, evalM assign m) =
      if (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
         (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
         (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → valBufDst j pos = false) ∧
         (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
           ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
             srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
           ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
           ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
             prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
           ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
             valBufDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = valBufSrc i ⟨prefSrc i r_s + q_s, h2⟩) ∧
         assign = good
      then 1 else 0 := by
    intro assign
    have h01 : ∀ m : StageMod S_src S_dst, evalM assign m = 0 ∨ evalM assign m = 1 := by
      intro m; cases m with
      | mSrcRoute i => rw [heSrc]; split_ifs <;> simp
      | mTransport => rw [heTr]; split_ifs <;> simp
      | mDstRoute j => rw [heDst]; split_ifs <;> simp
    rw [prod_eq_ite_of_zero_or_one _ h01]
    congr 1; apply propext
    constructor
    · intro hall
      have hSrcAll : ∀ i : Fin S_src,
          (∀ pos : Fin (cap_src i), actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
          (∀ pos : Fin (cap_src i), assign (.vActOut i pos) = decide (pos.1 < totLenOut i)) ∧
          (∀ pos : Fin (cap_src i), assign (.vActOut i pos) = false → assign (.vValOut i pos) = false) ∧
          (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r →
            ∃ (h1 : srcRunDstOff i r + q < cap_src i) (h2 : prefSrc i r + q < cap_src i),
              assign (.vValOut i ⟨srcRunDstOff i r + q, h1⟩) = valBufSrc i ⟨prefSrc i r + q, h2⟩) := fun i => by
        have h := hall (.mSrcRoute i); rw [heSrc] at h
        by_contra hne; rw [if_neg hne] at h; exact zero_ne_one h
      have hTrAll :
          (∀ i : Fin S_src, totLenOut i ≤ cap_src i ∧ ∀ pos : Fin (cap_src i),
            if pos.1 < totLenOut i then
              assign (.vActOut i pos) = true ∧
              ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
                bitsToNat (fun b => assign (.vStrOut i pos b)) = d.1 ∧
                bitsToNat (fun b => assign (.vOffOut i pos b)) = pos.1 - prefOut i d
            else
              assign (.vActOut i pos) = false ∧
              bitsToNat (fun b => assign (.vStrOut i pos b)) = 0 ∧
              bitsToNat (fun b => assign (.vOffOut i pos b)) = 0 ∧
              assign (.vValOut i pos) = false) ∧
          (∀ j : Fin S_dst, totLenIn j ≤ cap_dst j ∧ ∀ pos : Fin (cap_dst j),
            if pos.1 < totLenIn j then
              assign (.vActIn j pos) = true ∧
              ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
                bitsToNat (fun b => assign (.vStrIn j pos b)) = d.1 ∧
                bitsToNat (fun b => assign (.vOffIn j pos b)) = pos.1 - prefIn j d
            else
              assign (.vActIn j pos) = false ∧
              bitsToNat (fun b => assign (.vStrIn j pos b)) = 0 ∧
              bitsToNat (fun b => assign (.vOffIn j pos b)) = 0 ∧
              assign (.vValIn j pos) = false) ∧
          (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
            edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
          (∀ i d, 0 < lenOut i d →
            ∃ j d', 0 < lenIn j d' ∧
              edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
              ∀ q : ℕ, q < lenOut i d →
                ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
                  assign (.vValIn j ⟨prefIn j d' + q, h1⟩) =
                    assign (.vValOut i ⟨prefOut i d + q, h2⟩)) ∧
          (∀ j d', 0 < lenIn j d' →
            ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d') := by
        have h := hall .mTransport; rw [heTr] at h
        by_contra hne; rw [if_neg hne] at h; exact zero_ne_one h
      have hDstAll : ∀ j : Fin S_dst,
          (∀ pos : Fin (cap_dst j), assign (.vActIn j pos) = decide (pos.1 < totDst j)) ∧
          (∀ pos : Fin (cap_dst j), actBufDst j pos = decide (pos.1 < totDst j)) ∧
          (∀ pos : Fin (cap_dst j), actBufDst j pos = false → valBufDst j pos = false) ∧
          (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r →
            ∃ (h1 : dstRunOutOff j r + q < cap_dst j) (h2 : prefDst j r + q < cap_dst j),
              valBufDst j ⟨dstRunOutOff j r + q, h1⟩ = assign (.vValIn j ⟨prefDst j r + q, h2⟩)) := fun j => by
        have h := hall (.mDstRoute j); rw [heDst] at h
        by_contra hne; rw [if_neg hne] at h; exact zero_ne_one h
      have hAssignGood : assign = good := by
        funext v; cases v with
        | vActOut i pos => exact (hSrcAll i).2.1 pos
        | vActIn j pos =>
          rw [(hDstAll j).1 pos]
          exact decide_eq_decide.mpr (by rw [(hV6 j).1])
        | vStrOut i pos b =>
          have h := (hTrAll.1 i).2 pos
          by_cases hlt : pos.1 < totLenOut i
          · simp only [if_pos hlt] at h
            obtain ⟨d, hda, hdb, hst, _⟩ := h.2
            have hsp := Classical.choose_spec (prefSum_exists_run (lenOut i) hlt)
            have hdeq : d = Classical.choose (prefSum_exists_run (lenOut i) hlt) :=
              prefSum_run_unique (lenOut i) hda hdb hsp.1 hsp.2
            have heq : (fun b => assign (.vStrOut i pos b)) = natToBits B_s_out d.1 :=
              bitsToNat_inj (by rw [hst, bitsToNat_natToBits _ _ (lt_of_lt_of_le d.2 hBsOut)])
            dsimp only [good]; rw [dif_pos hlt, ← hdeq]; exact congrFun heq b
          · simp only [if_neg hlt] at h
            have heq : (fun b => assign (.vStrOut i pos b)) = (fun _ => false) :=
              bitsToNat_inj (by rw [h.2.1]; unfold bitsToNat; simp)
            dsimp only [good]; rw [dif_neg hlt]; exact congrFun heq b
        | vOffOut i pos b =>
          have h := (hTrAll.1 i).2 pos
          by_cases hlt : pos.1 < totLenOut i
          · simp only [if_pos hlt] at h
            obtain ⟨d, hda, hdb, _, hof⟩ := h.2
            have hsp := Classical.choose_spec (prefSum_exists_run (lenOut i) hlt)
            have hdeq : d = Classical.choose (prefSum_exists_run (lenOut i) hlt) :=
              prefSum_run_unique (lenOut i) hda hdb hsp.1 hsp.2
            have heq : (fun b => assign (.vOffOut i pos b)) = natToBits B_pos (pos.1 - prefOut i d) :=
              bitsToNat_inj (by rw [hof, bitsToNat_natToBits _ _ (by have := hBpSrc i; have := pos.2; omega)])
            dsimp only [good]; rw [dif_pos hlt, ← hdeq]; exact congrFun heq b
          · simp only [if_neg hlt] at h
            have heq : (fun b => assign (.vOffOut i pos b)) = (fun _ => false) :=
              bitsToNat_inj (by rw [h.2.2.1]; unfold bitsToNat; simp)
            dsimp only [good]; rw [dif_neg hlt]; exact congrFun heq b
        | vValOut i pos =>
          by_cases hlt : pos.1 < totLenOut i
          · obtain ⟨r, q, hq, heq⟩ := fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i)
              (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2 pos.1 hlt
            obtain ⟨h1, h2, hv⟩ := (hSrcAll i).2.2.2 r q hq
            have hp : pos = ⟨srcRunDstOff i r + q, h1⟩ := Fin.ext heq.symm
            rw [hp, hv]; dsimp only [good]; exact (hvOut0_eq i r q hq h1 h2).symm
          · have hf : assign (.vActOut i pos) = false := by rw [(hSrcAll i).2.1 pos]; simp [hlt]
            rw [(hSrcAll i).2.2.1 pos hf]; dsimp only [good, vOut0]; rw [dif_neg hlt]
        | vStrIn j pos b =>
          have h := (hTrAll.2.1 j).2 pos
          by_cases hlt : pos.1 < totLenIn j
          · simp only [if_pos hlt] at h
            obtain ⟨d, hda, hdb, hst, _⟩ := h.2
            have hsp := Classical.choose_spec (prefSum_exists_run (lenIn j) hlt)
            have hdeq : d = Classical.choose (prefSum_exists_run (lenIn j) hlt) :=
              prefSum_run_unique (lenIn j) hda hdb hsp.1 hsp.2
            have heq : (fun b => assign (.vStrIn j pos b)) = natToBits B_s_in d.1 :=
              bitsToNat_inj (by rw [hst, bitsToNat_natToBits _ _ (lt_of_lt_of_le d.2 hBsIn)])
            dsimp only [good]; rw [dif_pos hlt, ← hdeq]; exact congrFun heq b
          · simp only [if_neg hlt] at h
            have heq : (fun b => assign (.vStrIn j pos b)) = (fun _ => false) :=
              bitsToNat_inj (by rw [h.2.1]; unfold bitsToNat; simp)
            dsimp only [good]; rw [dif_neg hlt]; exact congrFun heq b
        | vOffIn j pos b =>
          have h := (hTrAll.2.1 j).2 pos
          by_cases hlt : pos.1 < totLenIn j
          · simp only [if_pos hlt] at h
            obtain ⟨d, hda, hdb, _, hof⟩ := h.2
            have hsp := Classical.choose_spec (prefSum_exists_run (lenIn j) hlt)
            have hdeq : d = Classical.choose (prefSum_exists_run (lenIn j) hlt) :=
              prefSum_run_unique (lenIn j) hda hdb hsp.1 hsp.2
            have heq : (fun b => assign (.vOffIn j pos b)) = natToBits B_pos (pos.1 - prefIn j d) :=
              bitsToNat_inj (by rw [hof, bitsToNat_natToBits _ _ (by have := hBpDst j; have := pos.2; omega)])
            dsimp only [good]; rw [dif_pos hlt, ← hdeq]; exact congrFun heq b
          · simp only [if_neg hlt] at h
            have heq : (fun b => assign (.vOffIn j pos b)) = (fun _ => false) :=
              bitsToNat_inj (by rw [h.2.2.1]; unfold bitsToNat; simp)
            dsimp only [good]; rw [dif_neg hlt]; exact congrFun heq b
        | vValIn j pos =>
          by_cases hlt : pos.1 < totLenIn j
          · obtain ⟨d', hd'a, hd'b⟩ := prefSum_exists_run (lenIn j) hlt
            obtain ⟨i, d, hlo, heid, hlen⟩ := hV5 j d' (by omega)
            obtain ⟨j0, d0', hli0, heid0, _, hval⟩ := hTrAll.2.2.2.1 i d hlo
            obtain ⟨rfl, rfl⟩ := hV2 j d' j0 d0' (by omega) hli0 (heid.symm.trans heid0.symm)
            obtain ⟨h1, h2, hveq⟩ := hval (pos.1 - prefIn j d') (by dsimp only [prefIn]; omega)
            have hp : pos = ⟨prefIn j d' + (pos.1 - prefIn j d'), h1⟩ := Fin.ext (by dsimp only [prefIn]; omega)
            rw [hp, hveq]
            have hltO : prefOut i d + (pos.1 - prefIn j d') < totLenOut i := by
              have ha := prefSum_add_le (lenOut i) d; dsimp only [prefOut, prefIn, totLenOut] at ha ⊢; omega
            obtain ⟨r, q, hq, hreq⟩ := fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i)
              (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2 (prefOut i d + (pos.1 - prefIn j d')) hltO
            obtain ⟨h1s, h2s, hvs⟩ := (hSrcAll i).2.2.2 r q hq
            have hfinO : (⟨prefOut i d + (pos.1 - prefIn j d'), h2⟩ : Fin (cap_src i)) =
                ⟨srcRunDstOff i r + q, h1s⟩ := Fin.ext hreq.symm
            rw [hfinO, hvs]
            dsimp only [good]
            rw [hvIn0_eq i d j d' hlo (by omega) heid.symm (pos.1 - prefIn j d')
              (by dsimp only [prefIn]; omega) h1 h2, hfinO, hvOut0_eq i r q hq h1s h2s]
          · have h := (hTrAll.2.1 j).2 pos; simp only [if_neg hlt] at h
            rw [h.2.2.2]; dsimp only [good, vIn0]; rw [dif_neg hlt]
      refine ⟨fun i => (hSrcAll i).1, fun j => (hDstAll j).2.1, ?_, ?_, hAssignGood⟩
      · intro j pos hnot
        exact (hDstAll j).2.2.1 pos (by rw [(hDstAll j).2.1 pos]; simp [hnot])
      · intro i r_s q_s hqs d hpoa hpob j d' hli heid r_d q_d hqd hmid
        obtain ⟨h1, h2, hvd⟩ := (hDstAll j).2.2.2 r_d q_d hqd
        obtain ⟨h1s, h2s, hvs⟩ := (hSrcAll i).2.2.2 r_s q_s hqs
        refine ⟨h1, h2s, ?_⟩
        rw [hvd, hAssignGood]; dsimp only [good]
        have hfin1 : (⟨prefDst j r_d + q_d, h2⟩ : Fin (cap_dst j)) =
            ⟨prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d), by rw [← hmid]; exact h2⟩ :=
          Fin.ext hmid
        rw [hfin1, hvIn0_eq i d j d' (by omega) hli heid (srcRunDstOff i r_s + q_s - prefOut i d)
          (by omega) (by rw [← hmid]; exact h2) (by omega)]
        have hfin2 : (⟨prefOut i d + (srcRunDstOff i r_s + q_s - prefOut i d), by omega⟩ :
            Fin (cap_src i)) = ⟨srcRunDstOff i r_s + q_s, h1s⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin2, hvOut0_eq i r_s q_s hqs h1s h2s]
    · rintro ⟨haSrc, haDst, hzero, hmatch, rfl⟩ m
      cases m with
      | mSrcRoute i =>
        rw [heSrc]; refine if_pos ⟨haSrc i, fun _ => rfl, fun pos hf => ?_, fun r q hq => ?_⟩
        · have hnot : ¬ (pos.1 < totLenOut i) := by simpa [good] using hf
          dsimp only [good, vOut0]; rw [dif_neg hnot]
        · have h1 : srcRunDstOff i r + q < cap_src i := lt_of_lt_of_le ((hV3 i).2.2.1 r q hq) (hV3 i).2.1
          have h2 : prefSrc i r + q < cap_src i := by
            have ha := prefSum_add_le (srcRunLen i) r; have hb := (hV3 i).1; have hc := (hV3 i).2.1
            dsimp only [prefSrc, totSrc, totLenOut] at ha hb hc ⊢; omega
          exact ⟨h1, h2, hvOut0_eq i r q hq h1 h2⟩
      | mDstRoute j =>
        rw [heDst]; refine if_pos ⟨fun pos => ?_, haDst j, fun pos hf => ?_, fun r q hq => ?_⟩
        · exact decide_eq_decide.mpr (by rw [(hV6 j).1])
        · exact hzero j pos (by rw [haDst j pos] at hf; simpa using hf)
        · have h1 : dstRunOutOff j r + q < cap_dst j := lt_of_lt_of_le ((hV6 j).2.2.1 r q hq) (hV6 j).2.1
          have h2 : prefDst j r + q < cap_dst j := by
            have ha := prefSum_add_le (dstRunLen j) r; have hb := (hV6 j).1; have hc := (hV6 j).2.1
            dsimp only [prefDst, totDst, totLenIn] at ha hb hc ⊢; omega
          refine ⟨h1, h2, ?_⟩
          have hmid_lt : prefDst j r + q < totLenIn j := by
            have ha := prefSum_add_le (dstRunLen j) r; have hb := (hV6 j).1
            dsimp only [prefDst, totDst, totLenIn] at ha hb ⊢; omega
          obtain ⟨d', hd'a, hd'b⟩ := prefSum_exists_run (lenIn j) hmid_lt
          obtain ⟨i, d, hlo, heid, hlen⟩ := hV5 j d' (by omega)
          let q_ch := prefDst j r + q - prefIn j d'
          have hms_lt : prefOut i d + q_ch < totLenOut i := by
            have ha := prefSum_add_le (lenOut i) d; dsimp only [prefOut, prefIn, totLenOut, q_ch] at ha ⊢; omega
          obtain ⟨r_s, q_s, hqs, hsrc_eq⟩ := fin_pigeonhole_surj (srcRunLen i) (srcRunDstOff i)
            (hV3 i).1 (hV3 i).2.2.1 (hV3 i).2.2.2 (prefOut i d + q_ch) hms_lt
          obtain ⟨h1', h2s, hvm⟩ := hmatch i r_s q_s hqs d
            (by rw [hsrc_eq]; exact Nat.le_add_right _ _)
            (by rw [hsrc_eq]; dsimp only [q_ch, prefIn]; omega)
            j d' (by omega) heid.symm r q hq (by rw [hsrc_eq]; dsimp only [q_ch, prefIn]; omega)
          rw [hvm]; dsimp only [good]
          have hfin1 : (⟨prefDst j r + q, h2⟩ : Fin (cap_dst j)) =
              ⟨prefIn j d' + q_ch, by dsimp only [q_ch, prefIn]; omega⟩ :=
            Fin.ext (by dsimp only [q_ch, prefIn]; omega)
          have h4 : srcRunDstOff i r_s + q_s < cap_src i := lt_of_lt_of_le ((hV3 i).2.2.1 r_s q_s hqs) (hV3 i).2.1
          rw [hfin1, hvIn0_eq i d j d' hlo (by omega) heid.symm q_ch (by dsimp only [q_ch, prefIn]; omega)
            (by dsimp only [q_ch, prefIn]; omega) (by rw [← hsrc_eq]; exact h4)]
          have hfin2 : (⟨prefOut i d + q_ch, by rw [← hsrc_eq]; exact h4⟩ : Fin (cap_src i)) =
              ⟨srcRunDstOff i r_s + q_s, h4⟩ := Fin.ext hsrc_eq.symm
          rw [hfin2, hvOut0_eq i r_s q_s hqs h4 h2s]
      | mTransport =>
        rw [heTr]; refine if_pos ⟨fun i => ⟨(hV3 i).2.1, fun pos => ?_⟩, fun j => ⟨(hV6 j).2.1, fun pos => ?_⟩,
          hV2, fun i d hlo => ?_, hV5⟩
        · by_cases hlt : pos.1 < totLenOut i
          · rw [if_pos hlt]
            let d := Classical.choose (prefSum_exists_run (lenOut i) hlt)
            have hsp := Classical.choose_spec (prefSum_exists_run (lenOut i) hlt)
            refine ⟨by dsimp only [good]; exact decide_eq_true hlt, d, hsp.1, hsp.2, ?_, ?_⟩
            · have : (fun b => good (.vStrOut i pos b)) = natToBits B_s_out d.1 := by
                funext b; dsimp only [good]; rw [dif_pos hlt]
              rw [this, bitsToNat_natToBits _ _ (lt_of_lt_of_le d.2 hBsOut)]
            · have : (fun b => good (.vOffOut i pos b)) = natToBits B_pos (pos.1 - prefOut i d) := by
                funext b; dsimp only [good]; rw [dif_pos hlt]
              rw [this, bitsToNat_natToBits _ _ (by have := hBpSrc i; have := pos.2; omega)]
          · rw [if_neg hlt]
            refine ⟨by dsimp only [good]; exact decide_eq_false hlt, ?_, ?_,
              by dsimp only [good, vOut0]; rw [dif_neg hlt]⟩
            · rw [show (fun b => good (.vStrOut i pos b)) = (fun _ => false) from
                funext fun _ => by dsimp only [good]; rw [dif_neg hlt]]; unfold bitsToNat; simp
            · rw [show (fun b => good (.vOffOut i pos b)) = (fun _ => false) from
                funext fun _ => by dsimp only [good]; rw [dif_neg hlt]]; unfold bitsToNat; simp
        · by_cases hlt : pos.1 < totLenIn j
          · rw [if_pos hlt]
            let d := Classical.choose (prefSum_exists_run (lenIn j) hlt)
            have hsp := Classical.choose_spec (prefSum_exists_run (lenIn j) hlt)
            refine ⟨by dsimp only [good]; exact decide_eq_true hlt, d, hsp.1, hsp.2, ?_, ?_⟩
            · have : (fun b => good (.vStrIn j pos b)) = natToBits B_s_in d.1 := by
                funext b; dsimp only [good]; rw [dif_pos hlt]
              rw [this, bitsToNat_natToBits _ _ (lt_of_lt_of_le d.2 hBsIn)]
            · have : (fun b => good (.vOffIn j pos b)) = natToBits B_pos (pos.1 - prefIn j d) := by
                funext b; dsimp only [good]; rw [dif_pos hlt]
              rw [this, bitsToNat_natToBits _ _ (by have := hBpDst j; have := pos.2; omega)]
          · rw [if_neg hlt]
            refine ⟨by dsimp only [good]; exact decide_eq_false hlt, ?_, ?_,
              by dsimp only [good, vIn0]; rw [dif_neg hlt]⟩
            · rw [show (fun b => good (.vStrIn j pos b)) = (fun _ => false) from
                funext fun _ => by dsimp only [good]; rw [dif_neg hlt]]; unfold bitsToNat; simp
            · rw [show (fun b => good (.vOffIn j pos b)) = (fun _ => false) from
                funext fun _ => by dsimp only [good]; rw [dif_neg hlt]]; unfold bitsToNat; simp
        · obtain ⟨j, d', hli, heid, hlen⟩ := hV4 i d hlo
          refine ⟨j, d', hli, heid, hlen, fun q hq => ?_⟩
          have h1 : prefIn j d' + q < cap_dst j := by
            have ha := prefSum_add_le (lenIn j) d'; have hb := (hV6 j).2.1; dsimp only [prefIn, totLenIn] at ha hb ⊢; omega
          have h2 : prefOut i d + q < cap_src i := by
            have ha := prefSum_add_le (lenOut i) d; have hb := (hV3 i).2.1; dsimp only [prefOut, totLenOut] at ha hb ⊢; omega
          exact ⟨h1, h2, hvIn0_eq i d j d' hlo hli heid q hq h1 h2⟩
  rw [Finset.sum_congr rfl fun assign _ => hEvalMod assign]
  by_cases hAll :
      (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
      (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
      ((∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → valBufDst j pos = false) ∧
       (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
         ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
           srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
         ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
         ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
           prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
         ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
           valBufDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = valBufSrc i ⟨prefSrc i r_s + q_s, h2⟩))
  · rw [if_pos hAll]
    have hterm : ∀ assign : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool,
        (if (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
            (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
            (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → valBufDst j pos = false) ∧
            (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
              ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
                srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
              ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
              ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
                prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
              ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
                valBufDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = valBufSrc i ⟨prefSrc i r_s + q_s, h2⟩) ∧
            assign = good
         then (1 : K) else 0) = if assign = good then 1 else 0 := by
      intro assign; by_cases h : assign = good
      · rw [if_pos ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2.2.2.2), if_neg h]
    rw [Finset.sum_congr rfl fun assign _ => hterm assign]
    exact sum_ite_eq_val good (1 : K)
  · rw [if_neg hAll]
    refine Finset.sum_eq_zero fun assign _ => ?_
    rw [if_neg (fun h' => hAll ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩)]

private def cTr : ℕ := Classical.choose SimpleOmega94.compression_step2_sharp_transport
private def cRr : ℕ := Classical.choose SimpleOmega94.compression_step2_ext_stage
private def cSt : ℕ := 6 * cTr + 3 * cRr + 2
private def cEs : ℕ := 3 * cSt + 2

private lemma extForwardStage_exists {K : Type} [Field K]
    (a : ℕ) (C_rt ζ : ℝ) (ha : 2 ≤ a) (hCrt : 0 < C_rt) (hζ : 0 < ζ)
    (hBij : ∀ (N_src N_dst w : ℕ),
      let M : ℕ := max 1 (max N_src N_dst)
      let h_c : ℕ := max 1 (Nat.clog 2 M)
      h_c ^ a ≤ w + 1 →
      let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
        let act_out (i : Fin N_src) : Bool :=
          input ⟨i.1 * (w + 1), by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
          input ⟨i.1 * (w + 1) + 1 + b.1, by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let act_in (j : Fin N_dst) : Bool :=
          input ⟨(N_src + j.1) * (w + 1), by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
          input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
            ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
      (netVol K activeBijFun : ℝ) ≤
        C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ)
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ)
    (hw : 1 ≤ w_chk)
    (hBsOut : D_out ≤ 2 ^ B_s_out) (hBsIn : D_in ≤ 2 ^ B_s_in)
    (hBpSrc : ∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos)
    (hBpDst : ∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos)
    (hWide :
      let K_out (i : Fin S_src) : ℕ := (cap_src i + w_chk - 1) / w_chk + D_out
      let K_in (j : Fin S_dst) : ℕ := (cap_dst j + w_chk - 1) / w_chk + D_in
      let N_src_chk : ℕ := ∑ i : Fin S_src, K_out i
      let N_dst_chk : ℕ := ∑ j : Fin S_dst, K_in j
      let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
      let h_st : ℕ := max 1 (Nat.clog 2 M_st)
      h_st ^ a ≤ B_e + 2 * B_pos + w_chk + 1) :
    let K_out (i : Fin S_src) : ℕ := (cap_src i + w_chk - 1) / w_chk + D_out
    let K_in (j : Fin S_dst) : ℕ := (cap_dst j + w_chk - 1) / w_chk + D_in
    let N_src_chk : ℕ := ∑ i : Fin S_src, K_out i
    let N_dst_chk : ℕ := ∑ j : Fin S_dst, K_in j
    let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
    let h_st : ℕ := max 1 (Nat.clog 2 M_st)
    let bufSrcOff (i : Fin S_src) : ℕ :=
      ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i'
    let totBufSrc : ℕ := ∑ i : Fin S_src, 2 * cap_src i
    let srcPlanW : ℕ := R_out * (2 * B_pos) + D_out * (B_e + B_pos)
    let totPlanSrc : ℕ := S_src * srcPlanW
    let dstPlanW : ℕ := D_in * (B_e + B_pos) + R_in * (2 * B_pos)
    let totPlanDst : ℕ := S_dst * dstPlanW
    let bufDstOff (j : Fin S_dst) : ℕ :=
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j'
    let totBufDst : ℕ := ∑ j : Fin S_dst, 2 * cap_dst j
    let totIn : ℕ := totBufSrc + totPlanSrc + totPlanDst + totBufDst
    let k_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
    let k_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
    let k_chk_out (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + K_out i))
    let k_chk_in (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + K_in j))
    let k_rr_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (R_out + 2 * cap_src i))
    let k_rr_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (R_in + 2 * cap_dst j))
    ∃ N : TensorNet K totIn,
      N.isTrivalent ∧
      (∀ x : Fin totIn → Bool,
        let hBufSrcOff : ∀ i : Fin S_src, bufSrcOff i + 2 * cap_src i ≤ totBufSrc := fun i => by
          have := prefSum_add_le (fun i' : Fin S_src => 2 * cap_src i') i
          dsimp only [bufSrcOff, totBufSrc]; exact this
        let hBufDstOff : ∀ j : Fin S_dst, bufDstOff j + 2 * cap_dst j ≤ totBufDst := fun j => by
          have := prefSum_add_le (fun j' : Fin S_dst => 2 * cap_dst j') j
          dsimp only [bufDstOff, totBufDst]; exact this
        let actBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
          x ⟨bufSrcOff i + pos.1 * 2, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
        let valBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
          x ⟨bufSrcOff i + pos.1 * 2 + 1, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
        let srcRunLen (i : Fin S_src) (r : Fin R_out) : ℕ :=
          bitsToNat fun b : Fin B_pos =>
            x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + b.1, by
              have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
        let srcRunDstOff (i : Fin S_src) (r : Fin R_out) : ℕ :=
          bitsToNat fun b : Fin B_pos =>
            x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + B_pos + b.1, by
              have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
        let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
          bitsToNat fun b : Fin B_e =>
            x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + b.1, by
              have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
        let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
          bitsToNat fun b : Fin B_pos =>
            x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + B_e + b.1, by
              have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
        let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
          bitsToNat fun b : Fin B_e =>
            x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + b.1, by
              have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
        let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
          bitsToNat fun b : Fin B_pos =>
            x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + B_e + b.1, by
              have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
        let dstRunLen (j : Fin S_dst) (r : Fin R_in) : ℕ :=
          bitsToNat fun b : Fin B_pos =>
            x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + b.1, by
              have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
        let dstRunOutOff (j : Fin S_dst) (r : Fin R_in) : ℕ :=
          bitsToNat fun b : Fin B_pos =>
            x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + B_pos + b.1, by
              have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
        let actBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
          x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2, by
            have := hBufDstOff j; dsimp only [totIn]; omega⟩
        let valBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
          x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2 + 1, by
            have := hBufDstOff j; dsimp only [totIn]; omega⟩
        let prefSrc (i : Fin S_src) (r : Fin R_out) : ℕ :=
          ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), srcRunLen i r'
        let totSrc (i : Fin S_src) : ℕ := ∑ r : Fin R_out, srcRunLen i r
        let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
          ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
        let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
        let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
          ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
        let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
        let prefDst (j : Fin S_dst) (r : Fin R_in) : ℕ :=
          ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), dstRunLen j r'
        let totDst (j : Fin S_dst) : ℕ := ∑ r : Fin R_in, dstRunLen j r
        let validPlan : Prop :=
          (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
            edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
          (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
            edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
          (∀ i : Fin S_src,
            totSrc i = totLenOut i ∧ totLenOut i ≤ cap_src i ∧
            (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r → srcRunDstOff i r + q < totLenOut i) ∧
            (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < srcRunLen i r₁ → q₂ < srcRunLen i r₂ →
              srcRunDstOff i r₁ + q₁ = srcRunDstOff i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
          (∀ i d, 0 < lenOut i d →
            ∃ j d', 0 < lenIn j d' ∧ edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d) ∧
          (∀ j d', 0 < lenIn j d' →
            ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d') ∧
          (∀ j : Fin S_dst,
            totDst j = totLenIn j ∧ totLenIn j ≤ cap_dst j ∧
            (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r → dstRunOutOff j r + q < totLenIn j) ∧
            (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < dstRunLen j r₁ → q₂ < dstRunLen j r₂ →
              dstRunOutOff j r₁ + q₁ = dstRunOutOff j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
        let valMatchesStage
            (vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
            (vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool) : Prop :=
          (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → vDst j pos = false) ∧
          (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
            ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
              srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
            ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
            ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
              prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
            ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
              vDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = vSrc i ⟨prefSrc i r_s + q_s, h2⟩)
        validPlan →
        N.eval x =
          if (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
             (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
             valMatchesStage valBufSrc valBufDst
          then 1 else 0) ∧
      (N.size : ℝ) ≤
        (cSt : ℝ) *
          (((∑ i : Fin S_src,
              (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
               2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
               (D_out + K_out i + 1) * (B_pos + 1) ^ 2 +
               2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
            ∑ j : Fin S_dst,
              (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
               2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
               (D_in + K_in j + 1) * (B_pos + 1) ^ 2 +
               2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) +
            totIn + 1 : ℕ) : ℝ) +
           C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  intro K_out K_in N_src_chk N_dst_chk M_st h_st
    bufSrcOff totBufSrc srcPlanW totPlanSrc dstPlanW totPlanDst bufDstOff totBufDst
    totIn k_src k_dst k_chk_out k_chk_in k_rr_src k_rr_dst
  let C_tr : ℕ := cTr
  let C_rr : ℕ := cRr
  have hTr := (Classical.choose_spec SimpleOmega94.compression_step2_sharp_transport).2
    K a C_rt ζ ha hCrt hζ hBij S_src S_dst cap_src cap_dst D_out D_in w_chk B_s_out B_s_in B_e B_pos
    hw hBsOut hBsIn hBpSrc hBpDst hWide
  obtain ⟨N_tr, hTrT, hTrE, hTrS⟩ := hTr
  let bitRecOutW : ℕ := 1 + B_s_out + B_pos + 1
  let bitRecInW : ℕ := 1 + B_s_in + B_pos + 1
  let srcSlotW (i : Fin S_src) : ℕ := D_out * (B_e + B_pos) + cap_src i * bitRecOutW
  let dstSlotW (j : Fin S_dst) : ℕ := D_in * (B_e + B_pos) + cap_dst j * bitRecInW
  let srcOff (i : Fin S_src) : ℕ :=
    ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i'
  let dstOff (j : Fin S_dst) : ℕ :=
    ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j'
  let totSrcW : ℕ := ∑ i : Fin S_src, srcSlotW i
  let totDstW : ℕ := ∑ j : Fin S_dst, dstSlotW j
  let rrSrcW (i : Fin S_src) : ℕ := R_out * (2 * B_pos) + 2 * cap_src i + 2 * cap_src i
  let rrDstW (j : Fin S_dst) : ℕ := R_in * (2 * B_pos) + 2 * cap_dst j + 2 * cap_dst j
  have hSrcNet : ∀ i : Fin S_src, ∃ N : TensorNet K (rrSrcW i),
      N.isTrivalent ∧
      N.eval = (fun input =>
        let len (r : Fin R_out) : ℕ :=
          bitsToNat fun b : Fin B_pos => input ⟨r.1 * (2 * B_pos) + b.1, by
            have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [rrSrcW] at h1 ⊢; omega⟩
        let dstBase (r : Fin R_out) : ℕ :=
          bitsToNat fun b : Fin B_pos => input ⟨r.1 * (2 * B_pos) + B_pos + b.1, by
            have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [rrSrcW] at h1 ⊢; omega⟩
        let actIn (pos : Fin (cap_src i)) : Bool := input ⟨R_out * (2 * B_pos) + pos.1 * 2, by dsimp only [rrSrcW]; omega⟩
        let valIn (pos : Fin (cap_src i)) : Bool := input ⟨R_out * (2 * B_pos) + pos.1 * 2 + 1, by dsimp only [rrSrcW]; omega⟩
        let actOut (pos : Fin (cap_src i)) : Bool := input ⟨R_out * (2 * B_pos) + 2 * cap_src i + pos.1 * 2, by dsimp only [rrSrcW]; omega⟩
        let valOut (pos : Fin (cap_src i)) : Bool := input ⟨R_out * (2 * B_pos) + 2 * cap_src i + pos.1 * 2 + 1, by dsimp only [rrSrcW]; omega⟩
        let pref (r : Fin R_out) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), len r'
        let totLen : ℕ := ∑ r : Fin R_out, len r
        if totLen ≤ cap_src i ∧
           (∀ pos : Fin (cap_src i), actIn pos = decide (pos.1 < totLen)) ∧
           (∀ (r : Fin R_out) (q : ℕ), q < len r → dstBase r + q < cap_src i) ∧
           (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < len r₁ → q₂ < len r₂ →
             dstBase r₁ + q₁ = dstBase r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂) ∧
           (∀ pos : Fin (cap_src i),
             actOut pos = true ↔ ∃ r : Fin R_out, ∃ q : ℕ, q < len r ∧ dstBase r + q = pos.1) ∧
           (∀ pos : Fin (cap_src i), actOut pos = false → valOut pos = false) ∧
           (∀ (r : Fin R_out) (q : ℕ), q < len r →
             ∃ (h1 : dstBase r + q < cap_src i) (h2 : pref r + q < cap_src i),
               valOut ⟨dstBase r + q, h1⟩ = valIn ⟨pref r + q, h2⟩)
        then 1 else 0) ∧
      N.size ≤ C_rr * 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2) := by
    intro i
    have hlt : cap_src i < 2 ^ B_pos := by have := hBpSrc i; omega
    have hVol := (Classical.choose_spec SimpleOmega94.compression_step2_ext_stage).2.1.2 K R_out (cap_src i) (cap_src i) B_pos hlt hlt
    obtain ⟨N, hT, hE, hS⟩ := exists_trivalent_of_netVol (K := K) (n := rrSrcW i) _
    have hkEq : max 1 (Nat.clog 2 (R_out + cap_src i + cap_src i)) = k_rr_src i := by
      dsimp only [k_rr_src]; congr 2; omega
    rw [hkEq] at hVol
    exact ⟨N, hT, hE, by rw [hS]; exact hVol⟩
  have hDstNet : ∀ j : Fin S_dst, ∃ N : TensorNet K (rrDstW j),
      N.isTrivalent ∧
      N.eval = (fun input =>
        let len (r : Fin R_in) : ℕ :=
          bitsToNat fun b : Fin B_pos => input ⟨r.1 * (2 * B_pos) + b.1, by
            have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [rrDstW] at h1 ⊢; omega⟩
        let dstBase (r : Fin R_in) : ℕ :=
          bitsToNat fun b : Fin B_pos => input ⟨r.1 * (2 * B_pos) + B_pos + b.1, by
            have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [rrDstW] at h1 ⊢; omega⟩
        let actIn (pos : Fin (cap_dst j)) : Bool := input ⟨R_in * (2 * B_pos) + pos.1 * 2, by dsimp only [rrDstW]; omega⟩
        let valIn (pos : Fin (cap_dst j)) : Bool := input ⟨R_in * (2 * B_pos) + pos.1 * 2 + 1, by dsimp only [rrDstW]; omega⟩
        let actOut (pos : Fin (cap_dst j)) : Bool := input ⟨R_in * (2 * B_pos) + 2 * cap_dst j + pos.1 * 2, by dsimp only [rrDstW]; omega⟩
        let valOut (pos : Fin (cap_dst j)) : Bool := input ⟨R_in * (2 * B_pos) + 2 * cap_dst j + pos.1 * 2 + 1, by dsimp only [rrDstW]; omega⟩
        let pref (r : Fin R_in) : ℕ := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), len r'
        let totLen : ℕ := ∑ r : Fin R_in, len r
        if totLen ≤ cap_dst j ∧
           (∀ pos : Fin (cap_dst j), actIn pos = decide (pos.1 < totLen)) ∧
           (∀ (r : Fin R_in) (q : ℕ), q < len r → dstBase r + q < cap_dst j) ∧
           (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < len r₁ → q₂ < len r₂ →
             dstBase r₁ + q₁ = dstBase r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂) ∧
           (∀ pos : Fin (cap_dst j),
             actOut pos = true ↔ ∃ r : Fin R_in, ∃ q : ℕ, q < len r ∧ dstBase r + q = pos.1) ∧
           (∀ pos : Fin (cap_dst j), actOut pos = false → valOut pos = false) ∧
           (∀ (r : Fin R_in) (q : ℕ), q < len r →
             ∃ (h1 : dstBase r + q < cap_dst j) (h2 : pref r + q < cap_dst j),
               valOut ⟨dstBase r + q, h1⟩ = valIn ⟨pref r + q, h2⟩)
        then 1 else 0) ∧
      N.size ≤ C_rr * 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2) := by
    intro j
    have hlt : cap_dst j < 2 ^ B_pos := by have := hBpDst j; omega
    have hVol := (Classical.choose_spec SimpleOmega94.compression_step2_ext_stage).2.1.2 K R_in (cap_dst j) (cap_dst j) B_pos hlt hlt
    obtain ⟨N, hT, hE, hS⟩ := exists_trivalent_of_netVol (K := K) (n := rrDstW j) _
    have hkEq : max 1 (Nat.clog 2 (R_in + cap_dst j + cap_dst j)) = k_rr_dst j := by
      dsimp only [k_rr_dst]; congr 2; omega
    rw [hkEq] at hVol
    exact ⟨N, hT, hE, by rw [hS]; exact hVol⟩
  let N_sr (i : Fin S_src) := Classical.choose (hSrcNet i)
  let N_dr (j : Fin S_dst) := Classical.choose (hDstNet j)
  let arity : StageMod S_src S_dst → ℕ
    | .mSrcRoute i => rrSrcW i
    | .mTransport => totSrcW + totDstW
    | .mDstRoute j => rrDstW j
  let net : ∀ m : StageMod S_src S_dst, TensorNet K (arity m)
    | .mSrcRoute i => N_sr i
    | .mTransport => N_tr
    | .mDstRoute j => N_dr j
  have hTriv : ∀ m : StageMod S_src S_dst, (net m).isTrivalent := by
    intro m; cases m with
    | mSrcRoute i => exact (Classical.choose_spec (hSrcNet i)).1
    | mTransport => exact hTrT
    | mDstRoute j => exact (Classical.choose_spec (hDstNet j)).1
  have hBufSrcOff : ∀ i : Fin S_src, bufSrcOff i + 2 * cap_src i ≤ totBufSrc := fun i =>
    prefSum_add_le (fun i' : Fin S_src => 2 * cap_src i') i
  have hBufDstOff : ∀ j : Fin S_dst, bufDstOff j + 2 * cap_dst j ≤ totBufDst := fun j =>
    prefSum_add_le (fun j' : Fin S_dst => 2 * cap_dst j') j
  let wireTr : Fin (totSrcW + totDstW) →
      StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos ⊕ Fin totIn := fun p =>
    if hp : p.1 < totSrcW then
      have hrun := prefSum_exists_run srcSlotW hp
      let i := Classical.choose hrun
      have hi := Classical.choose_spec hrun
      let rem := p.1 - srcOff i
      if h1 : rem < D_out * (B_e + B_pos) then
        Sum.inr ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + rem, by
          have hm : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm
          dsimp only [totIn, totPlanSrc, srcPlanW] at hm ⊢; omega⟩
      else
        let rem2 := rem - D_out * (B_e + B_pos)
        let pos : Fin (cap_src i) := ⟨rem2 / bitRecOutW, by
          have hrem_lt : rem < srcSlotW i := by dsimp only [rem, srcOff, i] at hi ⊢; omega
          have hlt : rem2 < cap_src i * bitRecOutW := by dsimp only [rem2, srcSlotW] at hrem_lt ⊢; omega
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩
        let off := rem2 % bitRecOutW
        if h2 : off = 0 then Sum.inl (.vActOut i pos)
        else if h3 : off < 1 + B_s_out then Sum.inl (.vStrOut i pos ⟨off - 1, by omega⟩)
        else if h4 : off < 1 + B_s_out + B_pos then Sum.inl (.vOffOut i pos ⟨off - 1 - B_s_out, by omega⟩)
        else Sum.inl (.vValOut i pos)
    else
      have hrun := prefSum_exists_run dstSlotW (pos := p.1 - totSrcW) (by have hp2 := p.2; dsimp only [totSrcW, totDstW] at hp2 ⊢; omega)
      let j := Classical.choose hrun
      have hj := Classical.choose_spec hrun
      let rem := p.1 - totSrcW - dstOff j
      if h1 : rem < D_in * (B_e + B_pos) then
        Sum.inr ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + rem, by
          have hm : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hm
          dsimp only [totIn, totPlanDst, dstPlanW] at hm ⊢; omega⟩
      else
        let rem2 := rem - D_in * (B_e + B_pos)
        let pos : Fin (cap_dst j) := ⟨rem2 / bitRecInW, by
          have hrem_lt : rem < dstSlotW j := by dsimp only [rem, dstOff, j] at hj ⊢; omega
          have hlt : rem2 < cap_dst j * bitRecInW := by dsimp only [rem2, dstSlotW] at hrem_lt ⊢; omega
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩
        let off := rem2 % bitRecInW
        if h2 : off = 0 then Sum.inl (.vActIn j pos)
        else if h3 : off < 1 + B_s_in then Sum.inl (.vStrIn j pos ⟨off - 1, by omega⟩)
        else if h4 : off < 1 + B_s_in + B_pos then Sum.inl (.vOffIn j pos ⟨off - 1 - B_s_in, by omega⟩)
        else Sum.inl (.vValIn j pos)
  let wire : ∀ m : StageMod S_src S_dst, Fin (arity m) →
      StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos ⊕ Fin totIn
    | .mSrcRoute i, p =>
        if h1 : p.1 < R_out * (2 * B_pos) then
          Sum.inr ⟨totBufSrc + i.1 * srcPlanW + p.1, by
            have hm : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hm; dsimp only [totIn, totPlanSrc, srcPlanW] at hm ⊢; omega⟩
        else if h2 : p.1 < R_out * (2 * B_pos) + 2 * cap_src i then
          Sum.inr ⟨bufSrcOff i + (p.1 - R_out * (2 * B_pos)), by
            have := hBufSrcOff i; dsimp only [totIn]; omega⟩
        else
          let rem := p.1 - (R_out * (2 * B_pos) + 2 * cap_src i)
          let pos : Fin (cap_src i) := ⟨rem / 2, by have := p.2; dsimp only [arity, rrSrcW] at this; omega⟩
          if rem % 2 = 0 then Sum.inl (.vActOut i pos) else Sum.inl (.vValOut i pos)
    | .mTransport, p => wireTr p
    | .mDstRoute j, p =>
        if h1 : p.1 < R_in * (2 * B_pos) then
          Sum.inr ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + p.1, by
            have hm : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at hm; dsimp only [totIn, totPlanDst, dstPlanW] at hm ⊢; omega⟩
        else if h2 : p.1 < R_in * (2 * B_pos) + 2 * cap_dst j then
          let rem := p.1 - R_in * (2 * B_pos)
          let pos : Fin (cap_dst j) := ⟨rem / 2, by omega⟩
          if rem % 2 = 0 then Sum.inl (.vActIn j pos) else Sum.inl (.vValIn j pos)
        else
          Sum.inr ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j +
            (p.1 - (R_in * (2 * B_pos) + 2 * cap_dst j)), by
            have := hBufDstOff j; have := p.2; dsimp only [totIn, arity, rrDstW] at this ⊢; omega⟩
  obtain ⟨N, hNT, hNE, hNS⟩ := compileTrivModNet
    (StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos) (StageMod S_src S_dst)
    arity net hTriv wire
  refine ⟨N, hNT, ?_, ?_⟩
  · intro x hBufSrcOff hBufDstOff actBufSrc valBufSrc srcRunLen srcRunDstOff
      edgeIdOut lenOut edgeIdIn lenIn dstRunLen dstRunOutOff actBufDst valBufDst
      prefSrc totSrc prefOut totLenOut prefIn totLenIn prefDst totDst validPlan valMatchesStage hValid
    rcases hValid with ⟨hV1, hV2, hV3, hV4, hV5, hV6⟩
    rw [hNE x]
    let evalM (assign : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool)
        (m : StageMod S_src S_dst) : K := (net m).eval (fun p => Sum.elim assign x (wire m p))
    have heSrc : ∀ assign (i : Fin S_src), evalM assign (.mSrcRoute i) =
        if (∀ pos : Fin (cap_src i), actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
           (∀ pos : Fin (cap_src i), assign (.vActOut i pos) = decide (pos.1 < totLenOut i)) ∧
           (∀ pos : Fin (cap_src i), assign (.vActOut i pos) = false → assign (.vValOut i pos) = false) ∧
           (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r →
             ∃ (h1 : srcRunDstOff i r + q < cap_src i) (h2 : prefSrc i r + q < cap_src i),
               assign (.vValOut i ⟨srcRunDstOff i r + q, h1⟩) = valBufSrc i ⟨prefSrc i r + q, h2⟩)
        then 1 else 0 := by
      intro assign i
      dsimp only [evalM, net]
      generalize hy : (fun p => Sum.elim assign x (wire (.mSrcRoute i) p)) = y
      refine decode_rr_eval R_out (cap_src i) B_pos (N_sr i) y
        (srcRunLen i) (srcRunDstOff i) (actBufSrc i) (valBufSrc i)
        (fun pos => assign (.vActOut i pos)) (fun pos => assign (.vValOut i pos))
        (hV3 i).1 (hV3 i).2.1 (hV3 i).2.2.1 (hV3 i).2.2.2
        (congrFun (Classical.choose_spec (hSrcNet i)).2.1 y) ?_ ?_ ?_ ?_ ?_ ?_
      · intro r; dsimp only [srcRunLen]; rw [← hy]; congr 1; funext b; dsimp only [wire]
        have hlt : r.1 * (2 * B_pos) + b.1 < R_out * (2 * B_pos) := by
          have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega
        rw [dif_pos hlt]; dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro r; dsimp only [srcRunDstOff]; rw [← hy]; congr 1; funext b; dsimp only [wire]
        have hlt : r.1 * (2 * B_pos) + B_pos + b.1 < R_out * (2 * B_pos) := by
          have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega
        rw [dif_pos hlt]; dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro pos; dsimp only [actBufSrc]; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_pos (by omega)]
        dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro pos; dsimp only [valBufSrc]; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_pos (by omega)]
        dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro pos; dsimp only; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hrem : R_out * (2 * B_pos) + 2 * cap_src i + pos.1 * 2 - (R_out * (2 * B_pos) + 2 * cap_src i) =
            pos.1 * 2 := by omega
        rw [if_pos (by rw [hrem]; omega)]
        dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only; rw [hrem]; omega)
      · intro pos; dsimp only; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hrem : R_out * (2 * B_pos) + 2 * cap_src i + pos.1 * 2 + 1 - (R_out * (2 * B_pos) + 2 * cap_src i) =
            pos.1 * 2 + 1 := by omega
        rw [if_neg (by rw [hrem]; omega)]
        dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only; rw [hrem]; omega)
    have heDst : ∀ assign (j : Fin S_dst), evalM assign (.mDstRoute j) =
        if (∀ pos : Fin (cap_dst j), assign (.vActIn j pos) = decide (pos.1 < totDst j)) ∧
           (∀ pos : Fin (cap_dst j), actBufDst j pos = decide (pos.1 < totDst j)) ∧
           (∀ pos : Fin (cap_dst j), actBufDst j pos = false → valBufDst j pos = false) ∧
           (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r →
             ∃ (h1 : dstRunOutOff j r + q < cap_dst j) (h2 : prefDst j r + q < cap_dst j),
               valBufDst j ⟨dstRunOutOff j r + q, h1⟩ = assign (.vValIn j ⟨prefDst j r + q, h2⟩))
        then 1 else 0 := by
      intro assign j
      dsimp only [evalM, net]
      generalize hy : (fun p => Sum.elim assign x (wire (.mDstRoute j) p)) = y
      have h6 := hV6 j
      have hRng6 : ∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r → dstRunOutOff j r + q < totDst j :=
        fun r q hq => by have h1 := h6.1; have h2 := h6.2.2.1 r q hq; dsimp only [totDst, totLenIn] at h1 h2 ⊢; omega
      refine decode_rr_eval R_in (cap_dst j) B_pos (N_dr j) y
        (dstRunLen j) (dstRunOutOff j)
        (fun pos => assign (.vActIn j pos)) (fun pos => assign (.vValIn j pos))
        (actBufDst j) (valBufDst j)
        rfl (by have h1 := h6.1; have h2 := h6.2.1; dsimp only [totDst, totLenIn] at h1 h2 ⊢; omega)
        hRng6 h6.2.2.2
        (congrFun (Classical.choose_spec (hDstNet j)).2.1 y) ?_ ?_ ?_ ?_ ?_ ?_
      · intro r; dsimp only [dstRunLen]; rw [← hy]; congr 1; funext b; dsimp only [wire]
        have hlt : r.1 * (2 * B_pos) + b.1 < R_in * (2 * B_pos) := by
          have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega
        rw [dif_pos hlt]; dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro r; dsimp only [dstRunOutOff]; rw [← hy]; congr 1; funext b; dsimp only [wire]
        have hlt : r.1 * (2 * B_pos) + B_pos + b.1 < R_in * (2 * B_pos) := by
          have h1 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega
        rw [dif_pos hlt]; dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro pos; dsimp only; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hrem : R_in * (2 * B_pos) + pos.1 * 2 - R_in * (2 * B_pos) = pos.1 * 2 := by omega
        rw [if_pos (by rw [hrem]; omega)]
        dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only; rw [hrem]; omega)
      · intro pos; dsimp only; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hrem : R_in * (2 * B_pos) + pos.1 * 2 + 1 - R_in * (2 * B_pos) = pos.1 * 2 + 1 := by omega
        rw [if_neg (by rw [hrem]; omega)]
        dsimp only [Sum.elim]; congr 2; exact Fin.ext (by dsimp only; rw [hrem]; omega)
      · intro pos; dsimp only [actBufDst]; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro pos; dsimp only [valBufDst]; rw [← hy]; dsimp only [wire]
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
    have heTr : ∀ assign, evalM assign .mTransport =
        if (∀ i : Fin S_src, totLenOut i ≤ cap_src i ∧ ∀ pos : Fin (cap_src i),
              if pos.1 < totLenOut i then
                assign (.vActOut i pos) = true ∧
                ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
                  bitsToNat (fun b => assign (.vStrOut i pos b)) = d.1 ∧
                  bitsToNat (fun b => assign (.vOffOut i pos b)) = pos.1 - prefOut i d
              else
                assign (.vActOut i pos) = false ∧
                bitsToNat (fun b => assign (.vStrOut i pos b)) = 0 ∧
                bitsToNat (fun b => assign (.vOffOut i pos b)) = 0 ∧
                assign (.vValOut i pos) = false) ∧
           (∀ j : Fin S_dst, totLenIn j ≤ cap_dst j ∧ ∀ pos : Fin (cap_dst j),
              if pos.1 < totLenIn j then
                assign (.vActIn j pos) = true ∧
                ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
                  bitsToNat (fun b => assign (.vStrIn j pos b)) = d.1 ∧
                  bitsToNat (fun b => assign (.vOffIn j pos b)) = pos.1 - prefIn j d
              else
                assign (.vActIn j pos) = false ∧
                bitsToNat (fun b => assign (.vStrIn j pos b)) = 0 ∧
                bitsToNat (fun b => assign (.vOffIn j pos b)) = 0 ∧
                assign (.vValIn j pos) = false) ∧
           (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
              edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
           (∀ i d, 0 < lenOut i d →
              ∃ j d', 0 < lenIn j d' ∧
                edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
                ∀ q : ℕ, q < lenOut i d →
                  ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
                    assign (.vValIn j ⟨prefIn j d' + q, h1⟩) =
                      assign (.vValOut i ⟨prefOut i d + q, h2⟩)) ∧
           (∀ j d', 0 < lenIn j d' →
              ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
        then 1 else 0 := by
      intro assign
      have hDec := st_transport_wire_decode (K := K) S_src S_dst cap_src cap_dst
        R_out R_in D_out D_in B_s_out B_s_in B_e B_pos
        totBufSrc totPlanSrc totPlanDst totBufDst totIn rfl
        srcPlanW dstPlanW rfl rfl rfl rfl
        bitRecOutW bitRecInW rfl rfl srcSlotW dstSlotW (fun _ => rfl) (fun _ => rfl)
        srcOff dstOff (fun _ => rfl) (fun _ => rfl) totSrcW totDstW rfl rfl assign x
      dsimp only [evalM, net, wire]
      generalize hy : (fun p => Sum.elim assign x (wireTr p)) = y
      refine decode_tr_eval S_src S_dst cap_src cap_dst D_out D_in B_s_out B_s_in B_e B_pos N_tr y
        edgeIdOut lenOut (fun i pos => assign (.vActOut i pos))
        (fun i pos => bitsToNat (fun b => assign (.vStrOut i pos b)))
        (fun i pos => bitsToNat (fun b => assign (.vOffOut i pos b)))
        (fun i pos => assign (.vValOut i pos))
        edgeIdIn lenIn (fun j pos => assign (.vActIn j pos))
        (fun j pos => bitsToNat (fun b => assign (.vStrIn j pos b)))
        (fun j pos => bitsToNat (fun b => assign (.vOffIn j pos b)))
        (fun j pos => assign (.vValIn j pos))
        hV1 (hTrE y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro i d; dsimp only [edgeIdOut]; rw [← hy]; congr 1; funext b; exact hDec.1 i d b _ _
      · intro i d; dsimp only [lenOut]; rw [← hy]; congr 1; funext b; exact hDec.2.1 i d b _ _
      · intro i pos; dsimp only; rw [← hy]; exact hDec.2.2.1 i pos _
      · intro i pos; dsimp only; rw [← hy]; congr 1; funext b; exact hDec.2.2.2.1 i pos b _
      · intro i pos; dsimp only; rw [← hy]; congr 1; funext b; exact hDec.2.2.2.2.1 i pos b _
      · intro i pos; dsimp only; rw [← hy]; exact hDec.2.2.2.2.2.1 i pos _
      · intro j d; dsimp only [edgeIdIn]; rw [← hy]; congr 1; funext b; exact hDec.2.2.2.2.2.2.1 j d b _ _
      · intro j d; dsimp only [lenIn]; rw [← hy]; congr 1; funext b; exact hDec.2.2.2.2.2.2.2.1 j d b _ _
      · intro j pos; dsimp only; rw [← hy]; exact hDec.2.2.2.2.2.2.2.2.1 j pos _
      · intro j pos; dsimp only; rw [← hy]; congr 1; funext b; exact hDec.2.2.2.2.2.2.2.2.2.1 j pos b _
      · intro j pos; dsimp only; rw [← hy]; congr 1; funext b; exact hDec.2.2.2.2.2.2.2.2.2.2.1 j pos b _
      · intro j pos; dsimp only; rw [← hy]; exact hDec.2.2.2.2.2.2.2.2.2.2.2 j pos _
    refine Eq.trans
      (b := ∑ assign : StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool,
        ∏ m : StageMod S_src S_dst, evalM assign m)
      (congrArg₂ (@Finset.sum (StageVar S_src S_dst cap_src cap_dst B_s_out B_s_in B_pos → Bool) K _)
        (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) rfl) ?_
    dsimp only [valMatchesStage]
    exact extStage_eval_collapse S_src S_dst cap_src cap_dst R_out R_in D_out D_in B_s_out B_s_in B_pos
      hBsOut hBsIn (fun i => by have := hBpSrc i; omega) (fun j => by have := hBpDst j; omega)
      actBufSrc valBufSrc srcRunLen srcRunDstOff edgeIdOut lenOut edgeIdIn lenIn dstRunLen dstRunOutOff
      actBufDst valBufDst evalM hV1 hV2 hV3 hV4 hV5 hV6 heSrc heDst heTr
  · -- Size bound
    have hModSum : (∑ m : StageMod S_src S_dst, 3 * (net m).size) ≤
        3 * ((∑ i : Fin S_src, C_rr * 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
          N_tr.size +
          (∑ j : Fin S_dst, C_rr * 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2))) := by
      have hEqv : (∑ m : StageMod S_src S_dst, (net m).size) =
          (∑ i : Fin S_src, (N_sr i).size) + N_tr.size + (∑ j : Fin S_dst, (N_dr j).size) := by
        let e : (Fin S_src ⊕ Unit ⊕ Fin S_dst) ≃ StageMod S_src S_dst :=
          { toFun := fun
              | Sum.inl i => .mSrcRoute i
              | Sum.inr (Sum.inl ()) => .mTransport
              | Sum.inr (Sum.inr j) => .mDstRoute j
            invFun := fun
              | .mSrcRoute i => Sum.inl i
              | .mTransport => Sum.inr (Sum.inl ())
              | .mDstRoute j => Sum.inr (Sum.inr j)
            left_inv := fun x => by rcases x with i | ⟨⟩ | j <;> rfl
            right_inv := fun x => by cases x <;> rfl }
        rw [← Equiv.sum_comp e]
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_mk, net]
        ring
      rw [← Finset.mul_sum, hEqv]
      have hS1 : ∑ i : Fin S_src, (N_sr i).size ≤
          ∑ i : Fin S_src, C_rr * 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2) :=
        Finset.sum_le_sum fun i _ => (Classical.choose_spec (hSrcNet i)).2.2
      have hS2 : ∑ j : Fin S_dst, (N_dr j).size ≤
          ∑ j : Fin S_dst, C_rr * 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2) :=
        Finset.sum_le_sum fun j _ => (Classical.choose_spec (hDstNet j)).2.2
      omega
    have hNle : N.size ≤
        3 * ((∑ i : Fin S_src, C_rr * 2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
          N_tr.size +
          (∑ j : Fin S_dst, C_rr * 2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2))) +
        ((∑ i : Fin S_src, cap_src i * (2 + B_s_out + B_pos)) +
         (∑ j : Fin S_dst, cap_dst j * (2 + B_s_in + B_pos))) + totIn := by
      rw [← card_stageVar]; omega
    change (N.size : ℝ) ≤ ((6 * C_tr + 3 * C_rr + 2 : ℕ) : ℝ) * _
    exact extStage_size_arith C_tr C_rr C_rt ζ hCrt S_src S_dst cap_src cap_dst
      D_out D_in w_chk B_s_out B_s_in B_e B_pos totIn M_st h_st K_out K_in
      k_src k_dst k_chk_out k_chk_in k_rr_src k_rr_dst
      (fun i => le_trans (by omega : cap_src i ≤ D_out + cap_src i + K_out i * w_chk) (le_pow_clog _))
      (fun i => le_trans (Nat.le_add_right _ _) (le_pow_clog _))
      (fun j => le_trans (by omega : cap_dst j ≤ D_in + cap_dst j + K_in j * w_chk) (le_pow_clog _))
      (fun j => le_trans (Nat.le_add_right _ _) (le_pow_clog _))
      N_tr.size N.size hTrS hNle

/-! ## Section 4: Part 3 — Multi-Stage External-Bit Forwarding Chain (`extForwardChainNet`) -/

private lemma extForwardChain_unique (L : ℕ)
    (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (stepRel : ∀ s : Fin L,
      (∀ i : Fin (S_st s.castSucc), Fin (cap_st s.castSucc i) → Bool) →
      (∀ j : Fin (S_st s.succ), Fin (cap_st s.succ j) → Bool) → Prop)
    (hStepUniq : ∀ (s : Fin L) (vSrc : ∀ i : Fin (S_st s.castSucc), Fin (cap_st s.castSucc i) → Bool),
      ∃! vDst : ∀ j : Fin (S_st s.succ), Fin (cap_st s.succ j) → Bool, stepRel s vSrc vDst)
    (v0 : ∀ i : Fin (S_st 0), Fin (cap_st 0 i) → Bool) :
    ∃! chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
      chainBuf 0 = v0 ∧
      ∀ s : Fin L, stepRel s (chainBuf s.castSucc) (chainBuf s.succ) := by
  induction L with
  | zero =>
    let cb : ∀ s : Fin 1, ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool := fun s =>
      have hs : s = 0 := Fin.ext (by omega)
      hs ▸ v0
    refine ⟨cb, ⟨rfl, fun s => s.elim0⟩, ?_⟩
    rintro c ⟨hc0, _⟩
    funext s; have hs : s = 0 := Fin.ext (by omega); subst hs; exact hc0
  | succ L ih =>
    let S_st' : Fin (L + 1) → ℕ := fun s => S_st s.castSucc
    let cap_st' : ∀ s : Fin (L + 1), Fin (S_st' s) → ℕ := fun s => cap_st s.castSucc
    let stepRel' : ∀ s : Fin L,
        (∀ i : Fin (S_st' s.castSucc), Fin (cap_st' s.castSucc i) → Bool) →
        (∀ j : Fin (S_st' s.succ), Fin (cap_st' s.succ j) → Bool) → Prop :=
      fun s => stepRel s.castSucc
    obtain ⟨cb', ⟨hcb0, hcbRel⟩, hcbUniq⟩ := ih S_st' cap_st' stepRel'
      (fun s => hStepUniq s.castSucc) v0
    have hLast := hStepUniq (Fin.last L) (cb' (Fin.last L))
    let vLast := Classical.choose hLast
    have hvLastSpec := Classical.choose_spec hLast
    let cb : ∀ s : Fin (L + 2), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool :=
      Fin.lastCases vLast cb'
    refine ⟨cb, ⟨?_, ?_⟩, ?_⟩
    · exact (Fin.lastCases_castSucc (motive := fun s => ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool)
        (0 : Fin (L + 1))).trans hcb0
    · intro s
      refine Fin.lastCases ?_ ?_ s
      · simpa [cb] using hvLastSpec.1
      · intro s'
        have h1 : cb s'.castSucc.castSucc = cb' s'.castSucc := by dsimp only [cb]; rw [Fin.lastCases_castSucc]
        have h2 : cb s'.castSucc.succ = cb' s'.succ :=
          Fin.lastCases_castSucc (motive := fun s => ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool)
            s'.succ
        rw [h1, h2]; exact hcbRel s'
    · rintro c ⟨hc0, hcRel⟩
      have hc' : (fun s : Fin (L + 1) => c s.castSucc) = cb' :=
        hcbUniq (fun s => c s.castSucc) ⟨hc0, fun s => hcRel s.castSucc⟩
      have hlast : c (Fin.last (L + 1)) = vLast := by
        apply hvLastSpec.2
        have hr := hcRel (Fin.last L)
        have hcast : c (Fin.last L).castSucc = cb' (Fin.last L) := congrFun hc' (Fin.last L)
        rw [hcast] at hr; exact hr
      funext s
      refine Fin.lastCases ?_ ?_ s
      · simpa [cb] using hlast
      · intro s'; simpa [cb] using congrFun hc' s'

private def ChainVar (L : ℕ) (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ) : Type :=
  Σ (m : Fin (L - 1)), Σ (i : Fin (S_st ⟨m.1 + 1, by omega⟩)),
    Fin (cap_st ⟨m.1 + 1, by omega⟩ i) × Bool

private instance instFintypeChainVar (L : ℕ) (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ) :
    Fintype (ChainVar L S_st cap_st) := by
  unfold ChainVar; infer_instance

private lemma card_chainVar (L : ℕ) (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ) :
    Fintype.card (ChainVar L S_st cap_st) ≤
      ∑ s : Fin L, ∑ j : Fin (S_st s.succ), 2 * cap_st s.succ j := by
  unfold ChainVar
  rw [Fintype.card_sigma]
  have hterm : ∀ m : Fin (L - 1),
      Fintype.card (Σ i : Fin (S_st ⟨m.1 + 1, by omega⟩), Fin (cap_st ⟨m.1 + 1, by omega⟩ i) × Bool) =
      ∑ j : Fin (S_st ⟨m.1 + 1, by omega⟩), 2 * cap_st ⟨m.1 + 1, by omega⟩ j := by
    intro m; rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  simp_rw [hterm]
  let emb : Fin (L - 1) ↪ Fin L :=
    ⟨fun m => ⟨m.1, by omega⟩, fun m₁ m₂ h => Fin.ext (@congrArg (Fin L) ℕ _ _ Fin.val h)⟩
  calc ∑ m : Fin (L - 1), ∑ j : Fin (S_st ⟨m.1 + 1, by omega⟩), 2 * cap_st ⟨m.1 + 1, by omega⟩ j
      = ∑ s ∈ Finset.univ.map emb, ∑ j : Fin (S_st s.succ), 2 * cap_st s.succ j := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ => rfl
    _ ≤ ∑ s : Fin L, ∑ j : Fin (S_st s.succ), 2 * cap_st s.succ j :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private def castCap {L : ℕ} {S_st : Fin (L + 1) → ℕ}
    {cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ}
    {s₁ s₂ : Fin (L + 1)} (h : s₁ = s₂) (i : Fin (S_st s₁))
    (pos : Fin (cap_st s₁ i)) : Fin (cap_st s₂ (Fin.cast (congrArg S_st h) i)) :=
  ⟨pos.1, by cases h; exact pos.2⟩

private lemma bufOff_congr {L : ℕ} {S_st : Fin (L + 1) → ℕ}
    (bufOff : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    {s₁ s₂ : Fin (L + 1)} (h : s₁ = s₂) (i : Fin (S_st s₁)) :
    bufOff s₁ i = bufOff s₂ (Fin.cast (congrArg S_st h) i) := by
  cases h; rfl

private lemma chainVar_eq_of_eq {L : ℕ} {S_st : Fin (L + 1) → ℕ}
    {cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ}
    {m : Fin (L - 1)} {s : Fin (L + 1)} (hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s)
    {i₁ i₂ : Fin (S_st s)} (hi : i₁ = i₂)
    {p₁ : Fin (cap_st s i₁)} {p₂ : Fin (cap_st s i₂)} (hp : p₁.1 = p₂.1)
    {b₁ b₂ : Bool} (hb : b₁ = b₂) :
    (⟨m, Fin.cast (congrArg S_st hmEq.symm) i₁, castCap hmEq.symm i₁ p₁, b₁⟩ : ChainVar L S_st cap_st) =
      ⟨m, Fin.cast (congrArg S_st hmEq.symm) i₂, castCap hmEq.symm i₂ p₂, b₂⟩ := by
  subst hi; subst hb
  have hpeq : p₁ = p₂ := Fin.ext hp
  subst hpeq; rfl

private def chainWire (L : ℕ) (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (totBuf : Fin (L + 1) → ℕ) (hTB : ∀ s, totBuf s = ∑ i : Fin (S_st s), 2 * cap_st s i)
    (bufOff : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (hBO : ∀ s i, bufOff s i = ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i')
    (totPlanSrc totPlanDst stagePlanW planOff : Fin L → ℕ)
    (hStPW : ∀ s, stagePlanW s = totPlanSrc s + totPlanDst s)
    (hPO : ∀ s, planOff s = ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s')
    (totPlans totChainIn : ℕ)
    (hTP : totPlans = ∑ s : Fin L, stagePlanW s)
    (hTCI : totChainIn = totBuf 0 + totPlans + totBuf (Fin.last L))
    (stageInW : Fin L → ℕ)
    (hSIW : ∀ s, stageInW s = totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ)
    (s : Fin L) (p : Fin (stageInW s)) : ChainVar L S_st cap_st ⊕ Fin totChainIn :=
  if h1 : p.1 < totBuf s.castSucc then
    if hs0 : s.1 = 0 then
      Sum.inr ⟨p.1, by
        have hsc : s.castSucc = 0 := Fin.ext hs0
        rw [hsc] at h1; omega⟩
    else
      let m : Fin (L - 1) := ⟨s.1 - 1, by omega⟩
      have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s.castSucc :=
        Fin.ext (by simp only [m, Fin.val_castSucc]; omega)
      have hrun := prefSum_exists_run (fun i : Fin (S_st s.castSucc) => 2 * cap_st s.castSucc i)
        (by rw [← hTB s.castSucc]; exact h1)
      let i := Classical.choose hrun
      have hi := Classical.choose_spec hrun
      let rem := p.1 - bufOff s.castSucc i
      let pos : Fin (cap_st s.castSucc i) := ⟨rem / 2, by
        have hrem_lt : rem < 2 * cap_st s.castSucc i := by
          dsimp only [rem, i] at hi ⊢; rw [hBO]; omega
        omega⟩
      let i' : Fin (S_st ⟨m.1 + 1, by omega⟩) := Fin.cast (congrArg S_st hmEq.symm) i
      let pos' : Fin (cap_st ⟨m.1 + 1, by omega⟩ i') := castCap hmEq.symm i pos
      Sum.inl ⟨m, i', pos', decide (rem % 2 ≠ 0)⟩
  else if h2 : p.1 < totBuf s.castSucc + totPlanSrc s + totPlanDst s then
    Sum.inr ⟨totBuf 0 + planOff s + (p.1 - totBuf s.castSucc), by
      have hp := prefSum_add_le stagePlanW s
      rw [← hTP, ← hPO s, hStPW s] at hp; omega⟩
  else
    let remB := p.1 - (totBuf s.castSucc + totPlanSrc s + totPlanDst s)
    if hsl : s.1 + 1 = L then
      Sum.inr ⟨totBuf 0 + totPlans + remB, by
        have hsc : s.succ = Fin.last L := Fin.ext hsl
        have htb : totBuf s.succ = totBuf (Fin.last L) := congrArg totBuf hsc
        have hsiw := hSIW s
        have hp2 := p.2
        omega⟩
    else
      let m : Fin (L - 1) := ⟨s.1, by omega⟩
      have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s.succ := Fin.ext rfl
      have hltB : remB < totBuf s.succ := by
        have hsiw := hSIW s; have hp2 := p.2; omega
      have hrun := prefSum_exists_run (fun j : Fin (S_st s.succ) => 2 * cap_st s.succ j)
        (by rw [← hTB s.succ]; exact hltB)
      let j := Classical.choose hrun
      have hj := Classical.choose_spec hrun
      let rem := remB - bufOff s.succ j
      let pos : Fin (cap_st s.succ j) := ⟨rem / 2, by
        have hrem_lt : rem < 2 * cap_st s.succ j := by
          dsimp only [rem, j] at hj ⊢; rw [hBO]; omega
        omega⟩
      let j' : Fin (S_st ⟨m.1 + 1, by omega⟩) := Fin.cast (congrArg S_st hmEq.symm) j
      let pos' : Fin (cap_st ⟨m.1 + 1, by omega⟩ j') := castCap hmEq.symm j pos
      Sum.inl ⟨m, j', pos', decide (rem % 2 ≠ 0)⟩

private lemma chain_wire_decode {K : Type} [Field K]
    (L : ℕ) (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (totBuf : Fin (L + 1) → ℕ) (hTB : ∀ s, totBuf s = ∑ i : Fin (S_st s), 2 * cap_st s i)
    (bufOff : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (hBO : ∀ s i, bufOff s i = ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i')
    (totPlanSrc totPlanDst stagePlanW planOff : Fin L → ℕ)
    (hStPW : ∀ s, stagePlanW s = totPlanSrc s + totPlanDst s)
    (hPO : ∀ s, planOff s = ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s')
    (totPlans totChainIn : ℕ)
    (hTP : totPlans = ∑ s : Fin L, stagePlanW s)
    (hTCI : totChainIn = totBuf 0 + totPlans + totBuf (Fin.last L))
    (stageInW : Fin L → ℕ)
    (hSIW : ∀ s, stageInW s = totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ)
    (assign : ChainVar L S_st cap_st → Bool)
    (x : Fin totChainIn → Bool) :
    let wireCh := chainWire L hL S_st cap_st totBuf hTB bufOff hBO totPlanSrc totPlanDst
      stagePlanW planOff hStPW hPO totPlans totChainIn hTP hTCI stageInW hSIW
    let stIn (s : Fin L) := fun p : Fin (stageInW s) => Sum.elim assign x (wireCh s p)
    -- Src buffer decoding
    (∀ (s : Fin L) (i : Fin (S_st s.castSucc)) (pos : Fin (cap_st s.castSucc i))
        (h1 : bufOff s.castSucc i + pos.1 * 2 < stageInW s)
        (h2 : bufOff s.castSucc i + pos.1 * 2 + 1 < stageInW s),
        (∀ (hs0 : s.1 = 0)
            (he1 : bufOff 0 (Fin.cast (congrArg S_st (Fin.ext hs0)) i) + pos.1 * 2 < totChainIn)
            (he2 : bufOff 0 (Fin.cast (congrArg S_st (Fin.ext hs0)) i) + pos.1 * 2 + 1 < totChainIn),
          stIn s ⟨bufOff s.castSucc i + pos.1 * 2, h1⟩ =
            x ⟨bufOff 0 (Fin.cast (congrArg S_st (Fin.ext hs0)) i) + pos.1 * 2, he1⟩ ∧
          stIn s ⟨bufOff s.castSucc i + pos.1 * 2 + 1, h2⟩ =
            x ⟨bufOff 0 (Fin.cast (congrArg S_st (Fin.ext hs0)) i) + pos.1 * 2 + 1, he2⟩) ∧
        (∀ (hs0 : s.1 ≠ 0),
          let m : Fin (L - 1) := ⟨s.1 - 1, by omega⟩
          have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s.castSucc :=
            Fin.ext (by simp only [m, Fin.val_castSucc]; omega)
          let i' : Fin (S_st ⟨m.1 + 1, by omega⟩) := Fin.cast (congrArg S_st hmEq.symm) i
          let pos' : Fin (cap_st ⟨m.1 + 1, by omega⟩ i') := castCap hmEq.symm i pos
          stIn s ⟨bufOff s.castSucc i + pos.1 * 2, h1⟩ = assign ⟨m, i', pos', false⟩ ∧
          stIn s ⟨bufOff s.castSucc i + pos.1 * 2 + 1, h2⟩ = assign ⟨m, i', pos', true⟩)) ∧
    -- Plan slice decoding (uniform for any offset inside `totPlanSrc s + totPlanDst s`)
    (∀ (s : Fin L) (off : ℕ) (_hoff : off < totPlanSrc s + totPlanDst s)
        (h1 : totBuf s.castSucc + off < stageInW s)
        (h2 : totBuf 0 + planOff s + off < totChainIn),
        stIn s ⟨totBuf s.castSucc + off, h1⟩ = x ⟨totBuf 0 + planOff s + off, h2⟩) ∧
    -- Dst buffer decoding
    (∀ (s : Fin L) (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j))
        (h1 : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 < stageInW s)
        (h2 : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1 < stageInW s),
        (∀ (hsl : s.1 + 1 = L)
            (he1 : totBuf 0 + totPlans + bufOff (Fin.last L) (Fin.cast (congrArg S_st (Fin.ext hsl)) j) + pos.1 * 2 < totChainIn)
            (he2 : totBuf 0 + totPlans + bufOff (Fin.last L) (Fin.cast (congrArg S_st (Fin.ext hsl)) j) + pos.1 * 2 + 1 < totChainIn),
          stIn s ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2, h1⟩ =
            x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) (Fin.cast (congrArg S_st (Fin.ext hsl)) j) + pos.1 * 2, he1⟩ ∧
          stIn s ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1, h2⟩ =
            x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) (Fin.cast (congrArg S_st (Fin.ext hsl)) j) + pos.1 * 2 + 1, he2⟩) ∧
        (∀ (hsl : s.1 + 1 ≠ L),
          let m : Fin (L - 1) := ⟨s.1, by omega⟩
          have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s.succ := Fin.ext rfl
          let j' : Fin (S_st ⟨m.1 + 1, by omega⟩) := Fin.cast (congrArg S_st hmEq.symm) j
          let pos' : Fin (cap_st ⟨m.1 + 1, by omega⟩ j') := castCap hmEq.symm j pos
          stIn s ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2, h1⟩ =
            assign ⟨m, j', pos', false⟩ ∧
          stIn s ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1, h2⟩ =
            assign ⟨m, j', pos', true⟩)) := by
  intro wireCh stIn
  refine ⟨?_, ?_, ?_⟩
  · -- Src buffer
    intro s i pos h1 h2
    have hlt1 : bufOff s.castSucc i + pos.1 * 2 < totBuf s.castSucc := by
      have := prefSum_add_le (fun i' : Fin (S_st s.castSucc) => 2 * cap_st s.castSucc i') i
      rw [hTB, hBO]; omega
    have hlt2 : bufOff s.castSucc i + pos.1 * 2 + 1 < totBuf s.castSucc := by
      have := prefSum_add_le (fun i' : Fin (S_st s.castSucc) => 2 * cap_st s.castSucc i') i
      rw [hTB, hBO]; omega
    constructor
    · intro hs0 he1 he2
      have hbo : bufOff s.castSucc i = bufOff 0 (Fin.cast (congrArg S_st (Fin.ext hs0)) i) :=
        bufOff_congr bufOff (Fin.ext hs0) i
      constructor
      · dsimp only [stIn, wireCh, chainWire]; rw [dif_pos hlt1, dif_pos hs0]; dsimp only [Sum.elim]
        congr 1; exact Fin.ext (by dsimp only; rw [hbo])
      · dsimp only [stIn, wireCh, chainWire]; rw [dif_pos hlt2, dif_pos hs0]; dsimp only [Sum.elim]
        congr 1; exact Fin.ext (by dsimp only; rw [hbo])
    · intro hs0
      let m : Fin (L - 1) := ⟨s.1 - 1, by omega⟩
      have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s.castSucc :=
        Fin.ext (by simp only [m, Fin.val_castSucc]; omega)
      have hrun1 : Classical.choose (prefSum_exists_run (fun i' : Fin (S_st s.castSucc) => 2 * cap_st s.castSucc i')
          (by rw [← hTB s.castSucc]; exact hlt1)) = i := by
        have hsp := Classical.choose_spec (prefSum_exists_run (fun i' : Fin (S_st s.castSucc) => 2 * cap_st s.castSucc i')
          (by rw [← hTB s.castSucc]; exact hlt1))
        exact prefSum_run_unique _ hsp.1 hsp.2 (by rw [← hBO]; omega) (by rw [← hBO]; omega)
      have hrun2 : Classical.choose (prefSum_exists_run (fun i' : Fin (S_st s.castSucc) => 2 * cap_st s.castSucc i')
          (by rw [← hTB s.castSucc]; exact hlt2)) = i := by
        have hsp := Classical.choose_spec (prefSum_exists_run (fun i' : Fin (S_st s.castSucc) => 2 * cap_st s.castSucc i')
          (by rw [← hTB s.castSucc]; exact hlt2))
        exact prefSum_run_unique _ hsp.1 hsp.2 (by rw [← hBO]; omega) (by rw [← hBO]; omega)
      constructor
      · dsimp only [stIn, wireCh, chainWire]; rw [dif_pos hlt1, dif_neg hs0]; dsimp only [Sum.elim]
        exact congrArg assign (chainVar_eq_of_eq hmEq hrun1
          (by dsimp only; rw [hrun1]; omega)
          (by rw [hrun1]; simp [show bufOff s.castSucc i + pos.1 * 2 - bufOff s.castSucc i = pos.1 * 2 by omega]))
      · dsimp only [stIn, wireCh, chainWire]; rw [dif_pos hlt2, dif_neg hs0]; dsimp only [Sum.elim]
        exact congrArg assign (chainVar_eq_of_eq hmEq hrun2
          (by dsimp only; rw [hrun2]; omega)
          (by rw [hrun2]; simp [show bufOff s.castSucc i + pos.1 * 2 + 1 - bufOff s.castSucc i = pos.1 * 2 + 1 by omega]))
  · -- Plan slice
    intro s off hoff h1 h2
    dsimp only [stIn, wireCh, chainWire]
    rw [dif_neg (by omega), dif_pos (by omega)]
    dsimp only [Sum.elim]; congr 1; exact Fin.ext (by dsimp only; omega)
  · -- Dst buffer
    intro s j pos h1 h2
    have hlt1 : bufOff s.succ j + pos.1 * 2 < totBuf s.succ := by
      have := prefSum_add_le (fun j' : Fin (S_st s.succ) => 2 * cap_st s.succ j') j
      rw [hTB, hBO]; omega
    have hlt2 : bufOff s.succ j + pos.1 * 2 + 1 < totBuf s.succ := by
      have := prefSum_add_le (fun j' : Fin (S_st s.succ) => 2 * cap_st s.succ j') j
      rw [hTB, hBO]; omega
    constructor
    · intro hsl he1 he2
      have hbo : bufOff s.succ j = bufOff (Fin.last L) (Fin.cast (congrArg S_st (Fin.ext hsl)) j) :=
        bufOff_congr bufOff (Fin.ext hsl) j
      constructor
      · dsimp only [stIn, wireCh, chainWire]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos hsl]; dsimp only [Sum.elim]
        congr 1; exact Fin.ext (by dsimp only; rw [← hbo]; omega)
      · dsimp only [stIn, wireCh, chainWire]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos hsl]; dsimp only [Sum.elim]
        congr 1; exact Fin.ext (by dsimp only; rw [← hbo]; omega)
    · intro hsl
      let m : Fin (L - 1) := ⟨s.1, by omega⟩
      have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s.succ := Fin.ext rfl
      have hsub1 : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 -
          (totBuf s.castSucc + totPlanSrc s + totPlanDst s) = bufOff s.succ j + pos.1 * 2 := by omega
      have hsub2 : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1 -
          (totBuf s.castSucc + totPlanSrc s + totPlanDst s) = bufOff s.succ j + pos.1 * 2 + 1 := by omega
      have hlt1' : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 -
          (totBuf s.castSucc + totPlanSrc s + totPlanDst s) < ∑ j' : Fin (S_st s.succ), 2 * cap_st s.succ j' := by
        rw [← hTB s.succ, hsub1]; exact hlt1
      have hlt2' : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1 -
          (totBuf s.castSucc + totPlanSrc s + totPlanDst s) < ∑ j' : Fin (S_st s.succ), 2 * cap_st s.succ j' := by
        rw [← hTB s.succ, hsub2]; exact hlt2
      have hrun1 : Classical.choose (prefSum_exists_run (fun j' : Fin (S_st s.succ) => 2 * cap_st s.succ j') hlt1') = j := by
        have hsp := Classical.choose_spec (prefSum_exists_run (fun j' : Fin (S_st s.succ) => 2 * cap_st s.succ j') hlt1')
        exact prefSum_run_unique _ hsp.1 hsp.2 (by rw [hsub1, ← hBO]; omega) (by rw [hsub1, ← hBO]; omega)
      have hrun2 : Classical.choose (prefSum_exists_run (fun j' : Fin (S_st s.succ) => 2 * cap_st s.succ j') hlt2') = j := by
        have hsp := Classical.choose_spec (prefSum_exists_run (fun j' : Fin (S_st s.succ) => 2 * cap_st s.succ j') hlt2')
        exact prefSum_run_unique _ hsp.1 hsp.2 (by rw [hsub2, ← hBO]; omega) (by rw [hsub2, ← hBO]; omega)
      constructor
      · dsimp only [stIn, wireCh, chainWire]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hsl]; dsimp only [Sum.elim]
        exact congrArg assign (chainVar_eq_of_eq hmEq hrun1
          (by dsimp only; rw [hrun1]; omega)
          (by rw [hrun1]; simp [show totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 -
            (totBuf s.castSucc + totPlanSrc s + totPlanDst s) - bufOff s.succ j = pos.1 * 2 by omega]))
      · dsimp only [stIn, wireCh, chainWire]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hsl]; dsimp only [Sum.elim]
        exact congrArg assign (chainVar_eq_of_eq hmEq hrun2
          (by dsimp only; rw [hrun2]; omega)
          (by rw [hrun2]; simp [show totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1 -
            (totBuf s.castSucc + totPlanSrc s + totPlanDst s) - bufOff s.succ j = pos.1 * 2 + 1 by omega]))

private lemma decode_stage_eval {K : Type} [Field K]
    (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
    (R_out R_in D_out D_in B_e B_pos : ℕ)
    (N_st : TensorNet K ((∑ i : Fin S_src, 2 * cap_src i) +
      S_src * (R_out * (2 * B_pos) + D_out * (B_e + B_pos)) +
      S_dst * (D_in * (B_e + B_pos) + R_in * (2 * B_pos)) +
      (∑ j : Fin S_dst, 2 * cap_dst j)))
    (y : Fin ((∑ i : Fin S_src, 2 * cap_src i) +
      S_src * (R_out * (2 * B_pos) + D_out * (B_e + B_pos)) +
      S_dst * (D_in * (B_e + B_pos) + R_in * (2 * B_pos)) +
      (∑ j : Fin S_dst, 2 * cap_dst j)) → Bool)
    (aS vS : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
    (aD vD : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool)
    (srl srd : Fin S_src → Fin R_out → ℕ)
    (eO lO : Fin S_src → Fin D_out → ℕ)
    (eI lI : Fin S_dst → Fin D_in → ℕ)
    (drl dro : Fin S_dst → Fin R_in → ℕ)
    (hValid :
      let tSrc (i : Fin S_src) := ∑ r : Fin R_out, srl i r
      let tOut (i : Fin S_src) := ∑ d : Fin D_out, lO i d
      let tIn (j : Fin S_dst) := ∑ d : Fin D_in, lI j d
      let tDst (j : Fin S_dst) := ∑ r : Fin R_in, drl j r
      (∀ i₁ d₁ i₂ d₂, 0 < lO i₁ d₁ → 0 < lO i₂ d₂ → eO i₁ d₁ = eO i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
      (∀ j₁ d₁ j₂ d₂, 0 < lI j₁ d₁ → 0 < lI j₂ d₂ → eI j₁ d₁ = eI j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
      (∀ i : Fin S_src, tSrc i = tOut i ∧ tOut i ≤ cap_src i ∧
        (∀ (r : Fin R_out) (q : ℕ), q < srl i r → srd i r + q < tOut i) ∧
        (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < srl i r₁ → q₂ < srl i r₂ →
          srd i r₁ + q₁ = srd i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
      (∀ i d, 0 < lO i d → ∃ j d', 0 < lI j d' ∧ eI j d' = eO i d ∧ lI j d' = lO i d) ∧
      (∀ j d', 0 < lI j d' → ∃ i d, 0 < lO i d ∧ eO i d = eI j d' ∧ lO i d = lI j d') ∧
      (∀ j : Fin S_dst, tDst j = tIn j ∧ tIn j ≤ cap_dst j ∧
        (∀ (r : Fin R_in) (q : ℕ), q < drl j r → dro j r + q < tIn j) ∧
        (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < drl j r₁ → q₂ < drl j r₂ →
          dro j r₁ + q₁ = dro j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))) :
    let bufSrcOff (i : Fin S_src) := ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i'
    let totBufSrc := ∑ i : Fin S_src, 2 * cap_src i
    let srcPlanW := R_out * (2 * B_pos) + D_out * (B_e + B_pos)
    let totPlanSrc := S_src * srcPlanW
    let dstPlanW := D_in * (B_e + B_pos) + R_in * (2 * B_pos)
    let totPlanDst := S_dst * dstPlanW
    let bufDstOff (j : Fin S_dst) := ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j'
    let fAS (i : Fin S_src) (pos : Fin (cap_src i)) := y ⟨bufSrcOff i + pos.1 * 2, by
      have := prefSum_add_le (fun i' => 2 * cap_src i') i; dsimp only [bufSrcOff] at this ⊢; omega⟩
    let fVS (i : Fin S_src) (pos : Fin (cap_src i)) := y ⟨bufSrcOff i + pos.1 * 2 + 1, by
      have := prefSum_add_le (fun i' => 2 * cap_src i') i; dsimp only [bufSrcOff] at this ⊢; omega⟩
    let fSRL (i : Fin S_src) (r : Fin R_out) := bitsToNat fun b : Fin B_pos =>
      y ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + b.1, by
        have h1 := Nat.mul_le_mul_right srcPlanW (by omega : i.1 + 1 ≤ S_src); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (2 * B_pos) (by omega : r.1 + 1 ≤ R_out); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, srcPlanW] at h1 ⊢; omega⟩
    let fSRD (i : Fin S_src) (r : Fin R_out) := bitsToNat fun b : Fin B_pos =>
      y ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + B_pos + b.1, by
        have h1 := Nat.mul_le_mul_right srcPlanW (by omega : i.1 + 1 ≤ S_src); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (2 * B_pos) (by omega : r.1 + 1 ≤ R_out); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, srcPlanW] at h1 ⊢; omega⟩
    let fEO (i : Fin S_src) (d : Fin D_out) := bitsToNat fun b : Fin B_e =>
      y ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + b.1, by
        have h1 := Nat.mul_le_mul_right srcPlanW (by omega : i.1 + 1 ≤ S_src); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, srcPlanW] at h1 ⊢; omega⟩
    let fLO (i : Fin S_src) (d : Fin D_out) := bitsToNat fun b : Fin B_pos =>
      y ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + B_e + b.1, by
        have h1 := Nat.mul_le_mul_right srcPlanW (by omega : i.1 + 1 ≤ S_src); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_out); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, srcPlanW] at h1 ⊢; omega⟩
    let fEI (j : Fin S_dst) (d : Fin D_in) := bitsToNat fun b : Fin B_e =>
      y ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + b.1, by
        have h1 := Nat.mul_le_mul_right dstPlanW (by omega : j.1 + 1 ≤ S_dst); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, totPlanSrc, srcPlanW, dstPlanW] at h1 ⊢; omega⟩
    let fLI (j : Fin S_dst) (d : Fin D_in) := bitsToNat fun b : Fin B_pos =>
      y ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + B_e + b.1, by
        have h1 := Nat.mul_le_mul_right dstPlanW (by omega : j.1 + 1 ≤ S_dst); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (B_e + B_pos) (by omega : d.1 + 1 ≤ D_in); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, totPlanSrc, srcPlanW, dstPlanW] at h1 ⊢; omega⟩
    let fDRL (j : Fin S_dst) (r : Fin R_in) := bitsToNat fun b : Fin B_pos =>
      y ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + b.1, by
        have h1 := Nat.mul_le_mul_right dstPlanW (by omega : j.1 + 1 ≤ S_dst); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (2 * B_pos) (by omega : r.1 + 1 ≤ R_in); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, totPlanSrc, srcPlanW, dstPlanW] at h1 ⊢; omega⟩
    let fDRO (j : Fin S_dst) (r : Fin R_in) := bitsToNat fun b : Fin B_pos =>
      y ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + B_pos + b.1, by
        have h1 := Nat.mul_le_mul_right dstPlanW (by omega : j.1 + 1 ≤ S_dst); rw [Nat.add_mul, one_mul] at h1
        have h2 := Nat.mul_le_mul_right (2 * B_pos) (by omega : r.1 + 1 ≤ R_in); rw [Nat.add_mul, one_mul] at h2
        dsimp only [totBufSrc, totPlanSrc, srcPlanW, dstPlanW] at h1 ⊢; omega⟩
    let fAD (j : Fin S_dst) (pos : Fin (cap_dst j)) := y ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2, by
      have := prefSum_add_le (fun j' => 2 * cap_dst j') j
      dsimp only [totBufSrc, totPlanSrc, totPlanDst, srcPlanW, dstPlanW, bufDstOff] at this ⊢; omega⟩
    let fVD (j : Fin S_dst) (pos : Fin (cap_dst j)) := y ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2 + 1, by
      have := prefSum_add_le (fun j' => 2 * cap_dst j') j
      dsimp only [totBufSrc, totPlanSrc, totPlanDst, srcPlanW, dstPlanW, bufDstOff] at this ⊢; omega⟩
    let fpSrc (i : Fin S_src) (r : Fin R_out) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), fSRL i r'
    let ftSrc (i : Fin S_src) := ∑ r : Fin R_out, fSRL i r
    let fpOut (i : Fin S_src) (d : Fin D_out) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), fLO i d'
    let ftOut (i : Fin S_src) := ∑ d : Fin D_out, fLO i d
    let fpIn (j : Fin S_dst) (d : Fin D_in) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), fLI j d'
    let ftIn (j : Fin S_dst) := ∑ d : Fin D_in, fLI j d
    let fpDst (j : Fin S_dst) (r : Fin R_in) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), fDRL j r'
    let ftDst (j : Fin S_dst) := ∑ r : Fin R_in, fDRL j r
    (((∀ i₁ d₁ i₂ d₂, 0 < fLO i₁ d₁ → 0 < fLO i₂ d₂ → fEO i₁ d₁ = fEO i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
       (∀ j₁ d₁ j₂ d₂, 0 < fLI j₁ d₁ → 0 < fLI j₂ d₂ → fEI j₁ d₁ = fEI j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
       (∀ i : Fin S_src, ftSrc i = ftOut i ∧ ftOut i ≤ cap_src i ∧
         (∀ (r : Fin R_out) (q : ℕ), q < fSRL i r → fSRD i r + q < ftOut i) ∧
         (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < fSRL i r₁ → q₂ < fSRL i r₂ →
           fSRD i r₁ + q₁ = fSRD i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
       (∀ i d, 0 < fLO i d → ∃ j d', 0 < fLI j d' ∧ fEI j d' = fEO i d ∧ fLI j d' = fLO i d) ∧
       (∀ j d', 0 < fLI j d' → ∃ i d, 0 < fLO i d ∧ fEO i d = fEI j d' ∧ fLO i d = fLI j d') ∧
       (∀ j : Fin S_dst, ftDst j = ftIn j ∧ ftIn j ≤ cap_dst j ∧
         (∀ (r : Fin R_in) (q : ℕ), q < fDRL j r → fDRO j r + q < ftIn j) ∧
         (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < fDRL j r₁ → q₂ < fDRL j r₂ →
           fDRO j r₁ + q₁ = fDRO j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))) →
      N_st.eval y =
        if (∀ i pos, fAS i pos = decide (pos.1 < ftSrc i)) ∧
           (∀ j pos, fAD j pos = decide (pos.1 < ftDst j)) ∧
           ((∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < ftDst j) → fVD j pos = false) ∧
            (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < fSRL i r_s →
              ∀ (d : Fin D_out), fpOut i d ≤ fSRD i r_s + q_s → fSRD i r_s + q_s < fpOut i d + fLO i d →
              ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < fLI j d' → fEI j d' = fEO i d →
              ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < fDRL j r_d →
                fpDst j r_d + q_d = fpIn j d' + (fSRD i r_s + q_s - fpOut i d) →
              ∃ (h1 : fDRO j r_d + q_d < cap_dst j) (h2 : fpSrc i r_s + q_s < cap_src i),
                fVD j ⟨fDRO j r_d + q_d, h1⟩ = fVS i ⟨fpSrc i r_s + q_s, h2⟩))
        then 1 else 0) →
    (∀ i pos, fAS i pos = aS i pos) → (∀ i pos, fVS i pos = vS i pos) →
    (∀ j pos, fAD j pos = aD j pos) → (∀ j pos, fVD j pos = vD j pos) →
    (∀ i r, fSRL i r = srl i r) → (∀ i r, fSRD i r = srd i r) →
    (∀ i d, fEO i d = eO i d) → (∀ i d, fLO i d = lO i d) →
    (∀ j d, fEI j d = eI j d) → (∀ j d, fLI j d = lI j d) →
    (∀ j r, fDRL j r = drl j r) → (∀ j r, fDRO j r = dro j r) →
    let pSrc (i : Fin S_src) (r : Fin R_out) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), srl i r'
    let tSrc (i : Fin S_src) := ∑ r : Fin R_out, srl i r
    let pOut (i : Fin S_src) (d : Fin D_out) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lO i d'
    let pIn (j : Fin S_dst) (d : Fin D_in) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lI j d'
    let pDst (j : Fin S_dst) (r : Fin R_in) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), drl j r'
    let tDst (j : Fin S_dst) := ∑ r : Fin R_in, drl j r
    N_st.eval y =
      if (∀ i pos, aS i pos = decide (pos.1 < tSrc i)) ∧
         (∀ j pos, aD j pos = decide (pos.1 < tDst j)) ∧
         ((∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < tDst j) → vD j pos = false) ∧
          (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srl i r_s →
            ∀ (d : Fin D_out), pOut i d ≤ srd i r_s + q_s → srd i r_s + q_s < pOut i d + lO i d →
            ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lI j d' → eI j d' = eO i d →
            ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < drl j r_d →
              pDst j r_d + q_d = pIn j d' + (srd i r_s + q_s - pOut i d) →
            ∃ (h1 : dro j r_d + q_d < cap_dst j) (h2 : pSrc i r_s + q_s < cap_src i),
              vD j ⟨dro j r_d + q_d, h1⟩ = vS i ⟨pSrc i r_s + q_s, h2⟩))
      then 1 else 0 := by
  intro bufSrcOff totBufSrc srcPlanW totPlanSrc dstPlanW totPlanDst bufDstOff
    fAS fVS fSRL fSRD fEO fLO fEI fLI fDRL fDRO fAD fVD fpSrc ftSrc fpOut ftOut fpIn ftIn fpDst ftDst
    hStageEy hAS hVS hAD hVD hSRL hSRD hEO hLO hEI hLI hDRL hDRO
  let P (xAS xVS : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
      (xAD xVD : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool)
      (xSRL xSRD : Fin S_src → Fin R_out → ℕ)
      (xEO xLO : Fin S_src → Fin D_out → ℕ)
      (xEI xLI : Fin S_dst → Fin D_in → ℕ)
      (xDRL xDRO : Fin S_dst → Fin R_in → ℕ) : Prop :=
    let pSrc (i : Fin S_src) (r : Fin R_out) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), xSRL i r'
    let tSrc (i : Fin S_src) := ∑ r : Fin R_out, xSRL i r
    let pOut (i : Fin S_src) (d : Fin D_out) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), xLO i d'
    let tOut (i : Fin S_src) := ∑ d : Fin D_out, xLO i d
    let pIn (j : Fin S_dst) (d : Fin D_in) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), xLI j d'
    let tIn (j : Fin S_dst) := ∑ d : Fin D_in, xLI j d
    let pDst (j : Fin S_dst) (r : Fin R_in) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), xDRL j r'
    let tDst (j : Fin S_dst) := ∑ r : Fin R_in, xDRL j r
    ((∀ i₁ d₁ i₂ d₂, 0 < xLO i₁ d₁ → 0 < xLO i₂ d₂ → xEO i₁ d₁ = xEO i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
     (∀ j₁ d₁ j₂ d₂, 0 < xLI j₁ d₁ → 0 < xLI j₂ d₂ → xEI j₁ d₁ = xEI j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
     (∀ i : Fin S_src, tSrc i = tOut i ∧ tOut i ≤ cap_src i ∧
       (∀ (r : Fin R_out) (q : ℕ), q < xSRL i r → xSRD i r + q < tOut i) ∧
       (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < xSRL i r₁ → q₂ < xSRL i r₂ →
         xSRD i r₁ + q₁ = xSRD i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
     (∀ i d, 0 < xLO i d → ∃ j d', 0 < xLI j d' ∧ xEI j d' = xEO i d ∧ xLI j d' = xLO i d) ∧
     (∀ j d', 0 < xLI j d' → ∃ i d, 0 < xLO i d ∧ xEO i d = xEI j d' ∧ xLO i d = xLI j d') ∧
     (∀ j : Fin S_dst, tDst j = tIn j ∧ tIn j ≤ cap_dst j ∧
       (∀ (r : Fin R_in) (q : ℕ), q < xDRL j r → xDRO j r + q < tIn j) ∧
       (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < xDRL j r₁ → q₂ < xDRL j r₂ →
         xDRO j r₁ + q₁ = xDRO j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))) →
    N_st.eval y =
      if (∀ i pos, xAS i pos = decide (pos.1 < tSrc i)) ∧
         (∀ j pos, xAD j pos = decide (pos.1 < tDst j)) ∧
         ((∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < tDst j) → xVD j pos = false) ∧
          (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < xSRL i r_s →
            ∀ (d : Fin D_out), pOut i d ≤ xSRD i r_s + q_s → xSRD i r_s + q_s < pOut i d + xLO i d →
            ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < xLI j d' → xEI j d' = xEO i d →
            ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < xDRL j r_d →
              pDst j r_d + q_d = pIn j d' + (xSRD i r_s + q_s - pOut i d) →
            ∃ (h1 : xDRO j r_d + q_d < cap_dst j) (h2 : pSrc i r_s + q_s < cap_src i),
              xVD j ⟨xDRO j r_d + q_d, h1⟩ = xVS i ⟨pSrc i r_s + q_s, h2⟩))
      then 1 else 0
  have hE : P fAS fVS fAD fVD fSRL fSRD fEO fLO fEI fLI fDRL fDRO := hStageEy
  rw [funext₂ hAS, funext₂ hVS, funext₂ hAD, funext₂ hVD, funext₂ hSRL, funext₂ hSRD,
      funext₂ hEO, funext₂ hLO, funext₂ hEI, funext₂ hLI, funext₂ hDRL, funext₂ hDRO] at hE
  exact hE hValid

private def chainStageAct {L : ℕ} (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (actBuf0 : ∀ i : Fin (S_st 0), Fin (cap_st 0 i) → Bool)
    (actBufL : ∀ j : Fin (S_st (Fin.last L)), Fin (cap_st (Fin.last L) j) → Bool)
    (assign : ChainVar L S_st cap_st → Bool)
    (s : Fin (L + 1)) (i : Fin (S_st s)) (pos : Fin (cap_st s i)) : Bool :=
  if hs0 : s.1 = 0 then
    let hEq : s = 0 := Fin.ext hs0
    actBuf0 (Fin.cast (congrArg S_st hEq) i) (castCap hEq i pos)
  else if hsl : s.1 = L then
    let hEq : s = Fin.last L := Fin.ext hsl
    actBufL (Fin.cast (congrArg S_st hEq) i) (castCap hEq i pos)
  else
    let m : Fin (L - 1) := ⟨s.1 - 1, by omega⟩
    have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s := Fin.ext (by dsimp only [m]; omega)
    assign ⟨m, Fin.cast (congrArg S_st hmEq.symm) i, castCap hmEq.symm i pos, false⟩

private def chainStageVal {L : ℕ} (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (valBuf0 : ∀ i : Fin (S_st 0), Fin (cap_st 0 i) → Bool)
    (valBufL : ∀ j : Fin (S_st (Fin.last L)), Fin (cap_st (Fin.last L) j) → Bool)
    (assign : ChainVar L S_st cap_st → Bool)
    (s : Fin (L + 1)) (i : Fin (S_st s)) (pos : Fin (cap_st s i)) : Bool :=
  if hs0 : s.1 = 0 then
    let hEq : s = 0 := Fin.ext hs0
    valBuf0 (Fin.cast (congrArg S_st hEq) i) (castCap hEq i pos)
  else if hsl : s.1 = L then
    let hEq : s = Fin.last L := Fin.ext hsl
    valBufL (Fin.cast (congrArg S_st hEq) i) (castCap hEq i pos)
  else
    let m : Fin (L - 1) := ⟨s.1 - 1, by omega⟩
    have hmEq : (⟨m.1 + 1, by omega⟩ : Fin (L + 1)) = s := Fin.ext (by dsimp only [m]; omega)
    assign ⟨m, Fin.cast (congrArg S_st hmEq.symm) i, castCap hmEq.symm i pos, true⟩

private lemma extForwardChain_sum_collapse {K : Type} [Field K]
    (L : ℕ) (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    {instF : Fintype (ChainVar L S_st cap_st → Bool)}
    (actBuf0 valBuf0 : ∀ i : Fin (S_st 0), Fin (cap_st 0 i) → Bool)
    (actBufL valBufL : ∀ j : Fin (S_st (Fin.last L)), Fin (cap_st (Fin.last L) j) → Bool)
    (totSrc : ∀ s : Fin L, Fin (S_st s.castSucc) → ℕ)
    (totDst : ∀ s : Fin L, Fin (S_st s.succ) → ℕ)
    (valMatchesStage : ∀ s : Fin L,
      (∀ i : Fin (S_st s.castSucc), Fin (cap_st s.castSucc i) → Bool) →
      (∀ j : Fin (S_st s.succ), Fin (cap_st s.succ j) → Bool) → Prop)
    (hConsist : ∀ (s : Fin L) (hs : s.1 + 1 < L) (j : Fin (S_st s.succ)),
      totDst s j =
        totSrc ⟨s.1 + 1, hs⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) j))
    (hUniq : ∃! cb : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
      cb 0 = valBuf0 ∧ ∀ s : Fin L, valMatchesStage s (cb s.castSucc) (cb s.succ))
    (fEval : (ChainVar L S_st cap_st → Bool) → Fin L → K)
    (hEvalSt : ∀ (assign : ChainVar L S_st cap_st → Bool) (s : Fin L),
      fEval assign s =
      if (∀ i pos, chainStageAct S_st cap_st actBuf0 actBufL assign s.castSucc i pos =
            decide (pos.1 < totSrc s i)) ∧
         (∀ j pos, chainStageAct S_st cap_st actBuf0 actBufL assign s.succ j pos =
            decide (pos.1 < totDst s j)) ∧
         valMatchesStage s
           (chainStageVal S_st cap_st valBuf0 valBufL assign s.castSucc)
           (chainStageVal S_st cap_st valBuf0 valBufL assign s.succ)
      then 1 else 0) :
    (∑ assign ∈ @Finset.univ (ChainVar L S_st cap_st → Bool) instF, ∏ s : Fin L, fEval assign s) =
      if (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
            actBuf0 i pos =
              decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
         (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
            actBufL j pos =
              decide (pos.1 < totDst ⟨L - 1, by omega⟩
                (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
         (∃ chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
            chainBuf 0 = valBuf0 ∧ chainBuf (Fin.last L) = valBufL ∧
            ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ))
      then 1 else 0 := by
  let cb0 := Classical.choose hUniq
  have hcb0Spec := Classical.choose_spec hUniq
  let good : ChainVar L S_st cap_st → Bool := fun ⟨m, i, pos, isVal⟩ =>
    if isVal then
      cb0 ⟨m.1 + 1, by omega⟩ i pos
    else
      decide (pos.1 < totDst ⟨m.1, by omega⟩ i)
  have hProd : ∀ assign : ChainVar L S_st cap_st → Bool,
      (∏ s : Fin L, fEval assign s) =
      if (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
            actBuf0 i pos =
              decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
         (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
            actBufL j pos =
              decide (pos.1 < totDst ⟨L - 1, by omega⟩
                (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
         cb0 (Fin.last L) = valBufL ∧
         assign = good
      then 1 else 0 := by
    intro assign
    simp_rw [hEvalSt assign]
    rw [prod_eq_ite_of_zero_or_one _ (fun _ => by split_ifs <;> simp)]
    congr 1; apply propext
    constructor
    · intro hall
      have hAll : ∀ s : Fin L,
          (∀ i pos, chainStageAct S_st cap_st actBuf0 actBufL assign s.castSucc i pos =
            decide (pos.1 < totSrc s i)) ∧
          (∀ j pos, chainStageAct S_st cap_st actBuf0 actBufL assign s.succ j pos =
            decide (pos.1 < totDst s j)) ∧
          valMatchesStage s
            (chainStageVal S_st cap_st valBuf0 valBufL assign s.castSucc)
            (chainStageVal S_st cap_st valBuf0 valBufL assign s.succ) := fun s => by
        have h := hall s; by_contra hne; rw [if_neg hne] at h; exact zero_ne_one h
      have hVal0 : chainStageVal S_st cap_st valBuf0 valBufL assign 0 = valBuf0 := by
        funext i pos; dsimp only [chainStageVal]; rw [dif_pos (Fin.val_zero (L + 1))]; rfl
      have hValL : chainStageVal S_st cap_st valBuf0 valBufL assign (Fin.last L) = valBufL := by
        funext j pos; dsimp only [chainStageVal]
        rw [dif_neg (by simp only [Fin.val_last]; omega), dif_pos (Fin.val_last L)]; rfl
      have hCbEq : chainStageVal S_st cap_st valBuf0 valBufL assign = cb0 :=
        hcb0Spec.2 (chainStageVal S_st cap_st valBuf0 valBufL assign) ⟨hVal0, fun s => (hAll s).2.2⟩
      refine ⟨?_, ?_, by rw [← hCbEq, hValL], ?_⟩
      · intro i pos
        have h := (hAll ⟨0, by omega⟩).1 (Fin.cast (congrArg S_st (Fin.ext rfl)) i) pos
        dsimp only [chainStageAct] at h
        rw [dif_pos (by simp only [Fin.val_castSucc])] at h; exact h
      · intro j pos
        have hsEq : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L :=
          Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega)
        let j' : Fin (S_st (⟨L - 1, by omega⟩ : Fin L).succ) :=
          Fin.cast (congrArg S_st hsEq.symm) j
        let pos' : Fin (cap_st (⟨L - 1, by omega⟩ : Fin L).succ j') := castCap hsEq.symm j pos
        have h := (hAll ⟨L - 1, by omega⟩).2.1 j' pos'
        dsimp only [chainStageAct] at h
        rw [dif_neg (by dsimp only [Fin.succ]; omega), dif_pos (by dsimp only [Fin.succ]; omega)] at h
        have hActL_congr : ∀ {j₁ j₂ : Fin (S_st (Fin.last L))} (hj : j₁ = j₂)
            {p₁ : Fin (cap_st (Fin.last L) j₁)} {p₂ : Fin (cap_st (Fin.last L) j₂)} (hp : p₁.1 = p₂.1),
            actBufL j₁ p₁ = actBufL j₂ p₂ := by
          intro j₁ j₂ hj p₁ p₂ hp; subst hj; congr 1; exact Fin.ext hp
        have hLHS : actBufL (Fin.cast (congrArg S_st hsEq) j') (castCap hsEq j' pos') = actBufL j pos :=
          hActL_congr (Fin.ext rfl) (by
            have hval : ∀ {s₁ s₂ : Fin (L + 1)} (he : s₁ = s₂) (a : Fin (S_st s₁)) (p : Fin (cap_st s₁ a)),
                (castCap he a p).1 = p.1 := by intro _ _ he _ _; subst he; rfl
            rw [hval, hval])
        rw [hLHS] at h
        simpa [j', pos', castCap] using h
      · funext ⟨m, i, pos, isVal⟩
        have hCV_congr : ∀ {m₁ m₂ : Fin (L - 1)} (hm : m₁ = m₂)
            {i₁ : Fin (S_st ⟨m₁.1 + 1, by have := m₁.2; omega⟩)}
            {i₂ : Fin (S_st ⟨m₂.1 + 1, by have := m₂.2; omega⟩)} (hi : i₁.1 = i₂.1)
            {p₁ : Fin (cap_st ⟨m₁.1 + 1, by have := m₁.2; omega⟩ i₁)}
            {p₂ : Fin (cap_st ⟨m₂.1 + 1, by have := m₂.2; omega⟩ i₂)} (hp : p₁.1 = p₂.1)
            (b : Bool),
            assign ⟨m₁, i₁, p₁, b⟩ = assign ⟨m₂, i₂, p₂, b⟩ := by
          intro m₁ m₂ hm i₁ i₂ hi p₁ p₂ hp b
          subst hm
          have hieq : i₁ = i₂ := Fin.ext hi
          subst hieq
          have hpeq : p₁ = p₂ := Fin.ext hp
          subst hpeq; rfl
        have hcastVal : ∀ {s₁ s₂ : Fin (L + 1)} (he : s₁ = s₂) (a : Fin (S_st s₁)) (p : Fin (cap_st s₁ a)),
            (castCap he a p).1 = p.1 := by intro _ _ he _ _; subst he; rfl
        cases isVal with
        | true =>
          have hm2 := m.2
          have h := congrFun (congrFun (congrFun hCbEq ⟨m.1 + 1, by omega⟩) i) pos
          dsimp only [chainStageVal] at h
          rw [dif_neg (by omega), dif_neg (by omega)] at h
          have hmeq : (⟨(⟨m.1 + 1, by omega⟩ : Fin (L + 1)).1 - 1, by dsimp only; omega⟩ : Fin (L - 1)) = m :=
            Fin.ext (by dsimp only; omega)
          have hLHS := hCV_congr hmeq (i₁ := Fin.cast (congrArg S_st (Fin.ext (by dsimp only; omega))) i)
            (i₂ := i) rfl
            (p₁ := castCap (Fin.ext (by dsimp only; omega)) i pos) (p₂ := pos) (hcastVal _ _ _) true
          rw [hLHS] at h; simpa [good] using h
        | false =>
          have hm2 := m.2
          have h := (hAll ⟨m.1, by omega⟩).2.1 i pos
          dsimp only [chainStageAct] at h
          rw [dif_neg (by dsimp only [Fin.succ]; omega), dif_neg (by dsimp only [Fin.succ]; omega)] at h
          have hmeq : (⟨(⟨m.1, by omega⟩ : Fin L).succ.1 - 1, by simp only [Fin.val_succ]; omega⟩ : Fin (L - 1)) = m :=
            Fin.ext (by dsimp only [Fin.succ]; omega)
          have hLHS := hCV_congr hmeq (i₁ := Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ]; omega))) i)
            (i₂ := i) rfl
            (p₁ := castCap (Fin.ext (by dsimp only [Fin.succ]; omega)) i pos) (p₂ := pos) (hcastVal _ _ _) false
          rw [hLHS] at h; simpa [good] using h
    · rintro ⟨hA0, hAL, hCbL, rfl⟩ s
      rw [if_pos]
      refine ⟨?_, ?_, ?_⟩
      · intro i pos
        by_cases hs0 : s.1 = 0
        · have hseq : s = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩ := Fin.ext hs0
          subst hseq
          dsimp only [chainStageAct]; rw [dif_pos (by simp only [Fin.val_castSucc])]
          exact hA0 i pos
        · dsimp only [chainStageAct]
          rw [dif_neg (by simp only [Fin.val_castSucc]; exact hs0),
              dif_neg (by have := s.2; simp only [Fin.val_castSucc]; omega)]
          dsimp only [good]; simp only [Bool.false_eq_true, ↓reduceIte, castCap]
          let sPrev : Fin L := ⟨s.1 - 1, by omega⟩
          have hsPrevSucc : sPrev.succ = s.castSucc := Fin.ext (by simp only [sPrev, Fin.val_succ, Fin.val_castSucc]; omega)
          have hC := hConsist sPrev (by dsimp only [sPrev]; omega)
            (Fin.cast (congrArg S_st hsPrevSucc.symm) i)
          have hTD_congr : ∀ {a b : Fin L} (hab : a = b) (u : Fin (S_st a.succ)) (v : Fin (S_st b.succ)),
              u.1 = v.1 → totDst a u = totDst b v := by
            intro a b hab u v huv; subst hab; congr 1; exact Fin.ext huv
          have hTS_congr : ∀ {a b : Fin L} (hab : a = b) (u : Fin (S_st a.castSucc)) (v : Fin (S_st b.castSucc)),
              u.1 = v.1 → totSrc a u = totSrc b v := by
            intro a b hab u v huv; subst hab; congr 1; exact Fin.ext huv
          have hEq1 : totDst ⟨s.castSucc.1 - 1, by have := s.2; simp only [Fin.val_castSucc]; omega⟩
              (Fin.cast (congrArg S_st (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))) i) =
              totDst sPrev (Fin.cast (congrArg S_st hsPrevSucc.symm) i) :=
            hTD_congr (Fin.ext (by simp only [sPrev, Fin.val_castSucc])) _ _ rfl
          have hEq2 : totSrc ⟨sPrev.1 + 1, by dsimp only [sPrev]; omega⟩
              (Fin.cast (congrArg S_st (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc])))
                (Fin.cast (congrArg S_st hsPrevSucc.symm) i)) = totSrc s i :=
            hTS_congr (Fin.ext (by dsimp only [sPrev]; omega)) _ _ rfl
          rw [hEq1, hC, hEq2]
          rfl
      · intro j pos
        by_cases hsl : s.1 + 1 = L
        · have hs2 := s.2
          have hseq : s = ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
          subst hseq
          dsimp only [chainStageAct]
          rw [dif_neg (by dsimp only [Fin.succ]; omega), dif_pos (by dsimp only [Fin.succ]; omega)]
          have hsc : (⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ : Fin L).succ = Fin.last L :=
            Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega)
          have h := hAL (Fin.cast (congrArg S_st hsc) j) (castCap hsc j pos)
          dsimp only [castCap] at h
          have hjEq : Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega)))
              (Fin.cast (congrArg S_st hsc) j) = j := Fin.ext rfl
          rwa [hjEq] at h
        · dsimp only [chainStageAct]
          rw [dif_neg (by dsimp only [Fin.succ]; omega),
              dif_neg (by simp only [Fin.val_succ]; exact hsl)]
          dsimp only [good]; simp only [Bool.false_eq_true, ↓reduceIte, castCap]
          have hTD_congr : ∀ {a b : Fin L} (hab : a = b) (u : Fin (S_st a.succ)) (v : Fin (S_st b.succ)),
              u.1 = v.1 → totDst a u = totDst b v := by
            intro a b hab u v huv; subst hab; congr 1; exact Fin.ext huv
          have hEq1 : totDst ⟨s.succ.1 - 1, by have := s.2; simp only [Fin.val_succ]; omega⟩
              (Fin.cast (congrArg S_st (Fin.ext (by simp only [Fin.val_succ]; omega))) j) = totDst s j :=
            hTD_congr (Fin.ext (by simp only [Fin.val_succ]; omega)) _ _ rfl
          rw [hEq1]
          rfl
      · have hSvEq : chainStageVal S_st cap_st valBuf0 valBufL good = cb0 := by
          funext t i pos
          by_cases ht0 : t.1 = 0
          · have ht : t = 0 := Fin.ext ht0; subst ht
            dsimp only [chainStageVal]; rw [dif_pos (Fin.val_zero (L + 1))]
            exact (congrFun (congrFun hcb0Spec.1.1 i) pos).symm
          · by_cases htl : t.1 = L
            · have ht : t = Fin.last L := Fin.ext htl; subst ht
              dsimp only [chainStageVal]
              rw [dif_neg (by simp only [Fin.val_last]; omega), dif_pos (Fin.val_last L)]
              exact (congrFun (congrFun hCbL i) pos).symm
            · dsimp only [chainStageVal]; rw [dif_neg ht0, dif_neg htl]
              dsimp only [good]; simp only [↓reduceIte]
              have hCb_congr : ∀ {t₁ t₂ : Fin (L + 1)} (ht : t₁ = t₂)
                  (a : Fin (S_st t₂)) (p : Fin (cap_st t₂ a)),
                  cb0 t₁ (Fin.cast (congrArg S_st ht.symm) a) (castCap ht.symm a p) = cb0 t₂ a p := by
                intro t₁ t₂ ht a p; subst ht; rfl
              have ht2 := t.2
              exact hCb_congr (Fin.ext (by dsimp only; omega)) i pos
        rw [hSvEq]; exact hcb0Spec.1.2 s
  rw [Finset.sum_congr rfl fun assign _ => hProd assign]
  have hExIff :
      (∃ chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
        chainBuf 0 = valBuf0 ∧ chainBuf (Fin.last L) = valBufL ∧
        ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ)) ↔
      cb0 (Fin.last L) = valBufL := by
    constructor
    · rintro ⟨cb, h0, hL', hR⟩
      have hEq := hcb0Spec.2 cb ⟨h0, hR⟩
      dsimp only [cb0]; rw [← hEq]; exact hL'
    · intro hL'; exact ⟨cb0, hcb0Spec.1.1, hL', hcb0Spec.1.2⟩
  by_cases hCond :
      (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
        actBuf0 i pos =
          decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
      (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
        actBufL j pos =
          decide (pos.1 < totDst ⟨L - 1, by omega⟩
            (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
      (∃ chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
        chainBuf 0 = valBuf0 ∧ chainBuf (Fin.last L) = valBufL ∧
        ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ))
  · rw [if_pos hCond]
    have hCbL : cb0 (Fin.last L) = valBufL := hExIff.mp hCond.2.2
    have hterm : ∀ assign : ChainVar L S_st cap_st → Bool,
        (if (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
              actBuf0 i pos =
                decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
            (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
              actBufL j pos =
                decide (pos.1 < totDst ⟨L - 1, by omega⟩
                  (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
            cb0 (Fin.last L) = valBufL ∧ assign = good
         then (1 : K) else 0) = if assign = good then 1 else 0 := by
      intro assign; by_cases h : assign = good
      · rw [if_pos ⟨hCond.1, hCond.2.1, hCbL, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2.2.2), if_neg h]
    rw [Finset.sum_congr rfl fun assign _ => hterm assign]
    exact sum_ite_eq_val (inst := instF) good (1 : K)
  · rw [if_neg hCond]
    refine Finset.sum_eq_zero fun assign _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, h3, _⟩
    exact hCond ⟨h1, h2, hExIff.mpr h3⟩

private lemma extForwardChain_size_helper
    (L C_st : ℕ) (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ) (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (stagePlanW stageInW nSize : Fin L → ℕ) (N_chain_size : ℕ)
    (rhs : Fin L → ℝ)
    (hSIW : ∀ s : Fin L, stageInW s =
      (∑ i : Fin (S_st s.castSucc), 2 * cap_st s.castSucc i) + stagePlanW s +
      (∑ j : Fin (S_st s.succ), 2 * cap_st s.succ j))
    (hNS : N_chain_size ≤
      (∑ s : Fin L, 3 * nSize s) +
      Fintype.card (ChainVar L S_st cap_st) +
      ((∑ i : Fin (S_st 0), 2 * cap_st 0 i) + (∑ s : Fin L, stagePlanW s) +
       (∑ j : Fin (S_st (Fin.last L)), 2 * cap_st (Fin.last L) j)))
    (hEach : ∀ s : Fin L, (nSize s : ℝ) ≤ (C_st : ℝ) * rhs s)
    (hSiwR : ∀ s : Fin L, (stageInW s : ℝ) ≤ rhs s) :
    (N_chain_size : ℝ) ≤ ((3 * C_st + 2 : ℕ) : ℝ) * ∑ s : Fin L, rhs s := by
  let totBuf (s : Fin (L + 1)) : ℕ := ∑ i : Fin (S_st s), 2 * cap_st s i
  have hCV : Fintype.card (ChainVar L S_st cap_st) ≤ ∑ s : Fin L, stageInW s := by
    refine le_trans (card_chainVar L S_st cap_st) (Finset.sum_le_sum fun s _ => ?_)
    rw [hSIW s]; omega
  have hTCI : totBuf 0 + (∑ s : Fin L, stagePlanW s) + totBuf (Fin.last L) ≤ ∑ s : Fin L, stageInW s := by
    have hL' : totBuf (Fin.last L) ≤ totBuf (⟨L - 1, by omega⟩ : Fin L).succ := by
      have hsc : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L :=
        Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega)
      rw [hsc]
    have hS0 : totBuf 0 ≤ ∑ s : Fin L, totBuf s.castSucc :=
      Finset.single_le_sum (f := fun s : Fin L => totBuf s.castSucc)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin L))
    have hSL : totBuf (Fin.last L) ≤ ∑ s : Fin L, totBuf s.succ :=
      le_trans hL' (Finset.single_le_sum (f := fun s : Fin L => totBuf s.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨L - 1, by omega⟩ : Fin L)))
    have hsum : ∑ s : Fin L, stageInW s =
        (∑ s : Fin L, totBuf s.castSucc) + (∑ s : Fin L, stagePlanW s) + (∑ s : Fin L, totBuf s.succ) := by
      simp_rw [hSIW]; simp only [Finset.sum_add_distrib]; rfl
    omega
  have hnat : N_chain_size ≤ 3 * (∑ s : Fin L, nSize s) + 2 * (∑ s : Fin L, stageInW s) := by
    rw [← Finset.mul_sum] at hNS; dsimp only [totBuf] at hTCI; omega
  have hSumR : (N_chain_size : ℝ) ≤ 3 * (∑ s : Fin L, (nSize s : ℝ)) + 2 * (∑ s : Fin L, (stageInW s : ℝ)) := by
    have hR : (N_chain_size : ℝ) ≤ ((3 * (∑ s : Fin L, nSize s) + 2 * (∑ s : Fin L, stageInW s) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR ⊢; exact hR
  have h1 : ∑ s : Fin L, (nSize s : ℝ) ≤ (C_st : ℝ) * ∑ s : Fin L, rhs s := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => hEach s
  have h2 : ∑ s : Fin L, (stageInW s : ℝ) ≤ ∑ s : Fin L, rhs s :=
    Finset.sum_le_sum fun s _ => hSiwR s
  push_cast; linarith

private lemma chain_plan_bits_eq {W M₁ M₂ base₁ base₂ off : ℕ}
    (y : Fin M₁ → Bool) (x : Fin M₂ → Bool)
    (hBit : ∀ b : Fin W, (h1 : base₁ + (off + b.1) < M₁) → (h2 : base₂ + (off + b.1) < M₂) →
      y ⟨base₁ + (off + b.1), h1⟩ = x ⟨base₂ + (off + b.1), h2⟩)
    (f1 : Fin W → Fin M₁) (f2 : Fin W → Fin M₂)
    (hf1 : ∀ b, (f1 b).1 = base₁ + (off + b.1))
    (hf2 : ∀ b, (f2 b).1 = base₂ + (off + b.1)) :
    bitsToNat (fun b => y (f1 b)) = bitsToNat (fun b => x (f2 b)) := by
  congr 1; funext b
  have h1 : base₁ + (off + b.1) < M₁ := hf1 b ▸ (f1 b).2
  have h2 : base₂ + (off + b.1) < M₂ := hf2 b ▸ (f2 b).2
  rw [show f1 b = ⟨base₁ + (off + b.1), h1⟩ from Fin.ext (hf1 b), hBit b h1 h2]
  exact congrArg x (Fin.ext (hf2 b).symm)

private lemma mul_add_lt_mul {u U v V : ℕ} (hu : u < U) (hv : v < V) : u * V + v < U * V := by
  have h : (u + 1) * V ≤ U * V := Nat.mul_le_mul_right V (by omega)
  rw [Nat.add_mul, one_mul] at h; omega

private lemma chain_src_buf_decode {L : ℕ} (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ) (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (totBuf : Fin (L + 1) → ℕ) (hTB : ∀ s, totBuf s = ∑ i : Fin (S_st s), 2 * cap_st s i)
    (bufOff : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (hBO : ∀ s i, bufOff s i = ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i')
    (totPlanSrc totPlanDst stagePlanW planOff : Fin L → ℕ)
    (hSPW : ∀ s, stagePlanW s = totPlanSrc s + totPlanDst s)
    (hPO : ∀ s, planOff s = ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s')
    (totPlans totChainIn : ℕ) (hTP : totPlans = ∑ s : Fin L, stagePlanW s)
    (hTCI : totChainIn = totBuf 0 + totPlans + totBuf (Fin.last L))
    (stageInW : Fin L → ℕ)
    (hSIW : ∀ s, stageInW s = totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ)
    (assign : ChainVar L S_st cap_st → Bool) (x : Fin totChainIn → Bool)
    (s : Fin L) (i : Fin (S_st s.castSucc)) (pos : Fin (cap_st s.castSucc i))
    (hlt1 : bufOff s.castSucc i + pos.1 * 2 < stageInW s)
    (hlt2 : bufOff s.castSucc i + pos.1 * 2 + 1 < stageInW s) :
    let wireCh := chainWire L hL S_st cap_st totBuf hTB bufOff hBO
      totPlanSrc totPlanDst stagePlanW planOff hSPW hPO totPlans totChainIn hTP hTCI stageInW hSIW
    let hBufOff : ∀ (t : Fin (L + 1)) (a : Fin (S_st t)), bufOff t a + 2 * cap_st t a ≤ totBuf t :=
      fun t a => by rw [hBO, hTB]; exact prefSum_add_le (fun a' => 2 * cap_st t a') a
    let actBuf0 (a : Fin (S_st 0)) (p : Fin (cap_st 0 a)) : Bool :=
      x ⟨bufOff 0 a + p.1 * 2, by have := hBufOff 0 a; omega⟩
    let valBuf0 (a : Fin (S_st 0)) (p : Fin (cap_st 0 a)) : Bool :=
      x ⟨bufOff 0 a + p.1 * 2 + 1, by have := hBufOff 0 a; omega⟩
    let actBufL (a : Fin (S_st (Fin.last L))) (p : Fin (cap_st (Fin.last L) a)) : Bool :=
      x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) a + p.1 * 2, by have := hBufOff (Fin.last L) a; omega⟩
    let valBufL (a : Fin (S_st (Fin.last L))) (p : Fin (cap_st (Fin.last L) a)) : Bool :=
      x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) a + p.1 * 2 + 1, by have := hBufOff (Fin.last L) a; omega⟩
    Sum.elim assign x (wireCh s ⟨bufOff s.castSucc i + pos.1 * 2, hlt1⟩) =
      chainStageAct S_st cap_st actBuf0 actBufL assign s.castSucc i pos ∧
    Sum.elim assign x (wireCh s ⟨bufOff s.castSucc i + pos.1 * 2 + 1, hlt2⟩) =
      chainStageVal S_st cap_st valBuf0 valBufL assign s.castSucc i pos := by
  intro wireCh hBufOff actBuf0 valBuf0 actBufL valBufL
  have hDec := (chain_wire_decode (K := ℚ) L hL S_st cap_st totBuf hTB bufOff hBO
    totPlanSrc totPlanDst stagePlanW planOff hSPW hPO totPlans totChainIn hTP hTCI stageInW hSIW assign x).1
    s i pos hlt1 hlt2
  by_cases hs0 : s.1 = 0
  · have hsc : s.castSucc = 0 := Fin.ext hs0
    have hpos : pos.1 < cap_st 0 (Fin.cast (congrArg S_st hsc) i) := (castCap hsc i pos).2
    have h1 := hDec.1 hs0
      (by have := hBufOff 0 (Fin.cast (congrArg S_st hsc) i); omega)
      (by have := hBufOff 0 (Fin.cast (congrArg S_st hsc) i); omega)
    constructor
    · dsimp only [wireCh] at h1 ⊢; rw [h1.1]; dsimp only [chainStageAct, actBuf0]
      rw [dif_pos (by simp only [Fin.val_castSucc]; exact hs0)]; congr 1
    · dsimp only [wireCh] at h1 ⊢; rw [h1.2]; dsimp only [chainStageVal, valBuf0]
      rw [dif_pos (by simp only [Fin.val_castSucc]; exact hs0)]; congr 1
  · have h1 := hDec.2 hs0
    constructor
    · dsimp only [wireCh] at h1 ⊢; rw [h1.1]; dsimp only [chainStageAct]
      rw [dif_neg (by simp only [Fin.val_castSucc]; exact hs0),
          dif_neg (by have := s.2; simp only [Fin.val_castSucc]; omega)]; rfl
    · dsimp only [wireCh] at h1 ⊢; rw [h1.2]; dsimp only [chainStageVal]
      rw [dif_neg (by simp only [Fin.val_castSucc]; exact hs0),
          dif_neg (by have := s.2; simp only [Fin.val_castSucc]; omega)]; rfl

private lemma chain_dst_buf_decode {L : ℕ} (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ) (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (totBuf : Fin (L + 1) → ℕ) (hTB : ∀ s, totBuf s = ∑ i : Fin (S_st s), 2 * cap_st s i)
    (bufOff : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (hBO : ∀ s i, bufOff s i = ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i')
    (totPlanSrc totPlanDst stagePlanW planOff : Fin L → ℕ)
    (hSPW : ∀ s, stagePlanW s = totPlanSrc s + totPlanDst s)
    (hPO : ∀ s, planOff s = ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s')
    (totPlans totChainIn : ℕ) (hTP : totPlans = ∑ s : Fin L, stagePlanW s)
    (hTCI : totChainIn = totBuf 0 + totPlans + totBuf (Fin.last L))
    (stageInW : Fin L → ℕ)
    (hSIW : ∀ s, stageInW s = totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ)
    (assign : ChainVar L S_st cap_st → Bool) (x : Fin totChainIn → Bool)
    (s : Fin L) (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j))
    (hlt1 : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 < stageInW s)
    (hlt2 : totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1 < stageInW s) :
    let wireCh := chainWire L hL S_st cap_st totBuf hTB bufOff hBO
      totPlanSrc totPlanDst stagePlanW planOff hSPW hPO totPlans totChainIn hTP hTCI stageInW hSIW
    let hBufOff : ∀ (t : Fin (L + 1)) (a : Fin (S_st t)), bufOff t a + 2 * cap_st t a ≤ totBuf t :=
      fun t a => by rw [hBO, hTB]; exact prefSum_add_le (fun a' => 2 * cap_st t a') a
    let actBuf0 (a : Fin (S_st 0)) (p : Fin (cap_st 0 a)) : Bool :=
      x ⟨bufOff 0 a + p.1 * 2, by have := hBufOff 0 a; omega⟩
    let valBuf0 (a : Fin (S_st 0)) (p : Fin (cap_st 0 a)) : Bool :=
      x ⟨bufOff 0 a + p.1 * 2 + 1, by have := hBufOff 0 a; omega⟩
    let actBufL (a : Fin (S_st (Fin.last L))) (p : Fin (cap_st (Fin.last L) a)) : Bool :=
      x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) a + p.1 * 2, by have := hBufOff (Fin.last L) a; omega⟩
    let valBufL (a : Fin (S_st (Fin.last L))) (p : Fin (cap_st (Fin.last L) a)) : Bool :=
      x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) a + p.1 * 2 + 1, by have := hBufOff (Fin.last L) a; omega⟩
    Sum.elim assign x (wireCh s ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2, hlt1⟩) =
      chainStageAct S_st cap_st actBuf0 actBufL assign s.succ j pos ∧
    Sum.elim assign x (wireCh s ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1, hlt2⟩) =
      chainStageVal S_st cap_st valBuf0 valBufL assign s.succ j pos := by
  intro wireCh hBufOff actBuf0 valBuf0 actBufL valBufL
  have hDec := (chain_wire_decode (K := ℚ) L hL S_st cap_st totBuf hTB bufOff hBO
    totPlanSrc totPlanDst stagePlanW planOff hSPW hPO totPlans totChainIn hTP hTCI stageInW hSIW assign x).2.2
    s j pos hlt1 hlt2
  by_cases hsl : s.1 + 1 = L
  · have hsc : s.succ = Fin.last L := Fin.ext hsl
    have hpos : pos.1 < cap_st (Fin.last L) (Fin.cast (congrArg S_st hsc) j) := (castCap hsc j pos).2
    have h1 := hDec.1 hsl
      (by have := hBufOff (Fin.last L) (Fin.cast (congrArg S_st hsc) j); omega)
      (by have := hBufOff (Fin.last L) (Fin.cast (congrArg S_st hsc) j); omega)
    constructor
    · dsimp only [wireCh] at h1 ⊢; rw [h1.1]; dsimp only [chainStageAct, actBufL]
      rw [dif_neg (by simp only [Fin.val_succ]; omega),
          dif_pos (by simp only [Fin.val_succ]; exact hsl)]; congr 1
    · dsimp only [wireCh] at h1 ⊢; rw [h1.2]; dsimp only [chainStageVal, valBufL]
      rw [dif_neg (by simp only [Fin.val_succ]; omega),
          dif_pos (by simp only [Fin.val_succ]; exact hsl)]; congr 1
  · have h1 := hDec.2 hsl
    constructor
    · dsimp only [wireCh] at h1 ⊢; rw [h1.1]; dsimp only [chainStageAct]
      rw [dif_neg (by simp only [Fin.val_succ]; omega),
          dif_neg (by simp only [Fin.val_succ]; exact hsl)]; congr 1
    · dsimp only [wireCh] at h1 ⊢; rw [h1.2]; dsimp only [chainStageVal]
      rw [dif_neg (by simp only [Fin.val_succ]; omega),
          dif_neg (by simp only [Fin.val_succ]; exact hsl)]; congr 1

private lemma fin_val_eq {n m k : ℕ} {h : m < n} (hk : m = k) : (⟨m, h⟩ : Fin n).1 = k := hk

private lemma ite_dec_eq {α : Type} {P : Prop} {d1 d2 : Decidable P} (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b := by
  rw [Subsingleton.elim d1 d2]

private lemma extForwardChain_evalSt {K : Type} [Field K]
    (L : ℕ) (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (R_out R_in D_out D_in B_e B_pos : Fin L → ℕ) :
    let totBuf (t : Fin (L + 1)) : ℕ := ∑ i : Fin (S_st t), 2 * cap_st t i
    let bufOff (t : Fin (L + 1)) (i : Fin (S_st t)) : ℕ :=
      ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st t) => i'.1 < i.1), 2 * cap_st t i'
    let srcPlanW (t : Fin L) : ℕ := R_out t * (2 * B_pos t) + D_out t * (B_e t + B_pos t)
    let dstPlanW (t : Fin L) : ℕ := D_in t * (B_e t + B_pos t) + R_in t * (2 * B_pos t)
    let totPlanSrc (t : Fin L) : ℕ := S_st t.castSucc * srcPlanW t
    let totPlanDst (t : Fin L) : ℕ := S_st t.succ * dstPlanW t
    let stagePlanW (t : Fin L) : ℕ := totPlanSrc t + totPlanDst t
    let planOff (t : Fin L) : ℕ :=
      ∑ t' ∈ Finset.univ.filter (fun t' : Fin L => t'.1 < t.1), stagePlanW t'
    let totPlans : ℕ := ∑ t : Fin L, stagePlanW t
    let totChainIn : ℕ := totBuf 0 + totPlans + totBuf (Fin.last L)
    let stageInW (t : Fin L) : ℕ := totBuf t.castSucc + totPlanSrc t + totPlanDst t + totBuf t.succ
    let wireCh := chainWire L hL S_st cap_st totBuf (fun _ => rfl) bufOff (fun _ _ => rfl)
      totPlanSrc totPlanDst stagePlanW planOff (fun _ => rfl) (fun _ => rfl)
      totPlans totChainIn rfl rfl stageInW (fun _ => rfl)
    ∀ (s : Fin L) (N_st : TensorNet K (stageInW s))
      (x : Fin totChainIn → Bool) (assign : ChainVar L S_st cap_st → Bool),
      let hBufOff : ∀ (t : Fin (L + 1)) (i : Fin (S_st t)), bufOff t i + 2 * cap_st t i ≤ totBuf t :=
        fun t i => prefSum_add_le (fun i' : Fin (S_st t) => 2 * cap_st t i') i
      let hPlanOff : ∀ t : Fin L, planOff t + stagePlanW t ≤ totPlans :=
        fun t => prefSum_add_le stagePlanW t
      let actBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
        x ⟨bufOff 0 i + pos.1 * 2, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
      let valBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
        x ⟨bufOff 0 i + pos.1 * 2 + 1, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
      let srcRunLen (t : Fin L) (i : Fin (S_st t.castSucc)) (r : Fin (R_out t)) : ℕ :=
        bitsToNat fun b : Fin (B_pos t) =>
          x ⟨totBuf 0 + planOff t + i.1 * srcPlanW t + r.1 * (2 * B_pos t) + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul r.2 (by omega : b.1 < 2 * B_pos t)
            have h1 := mul_add_lt_mul i.2 (show r.1 * (2 * B_pos t) + b.1 < srcPlanW t by dsimp only [srcPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanSrc] at hp ⊢; omega⟩
      let srcRunDstOff (t : Fin L) (i : Fin (S_st t.castSucc)) (r : Fin (R_out t)) : ℕ :=
        bitsToNat fun b : Fin (B_pos t) =>
          x ⟨totBuf 0 + planOff t + i.1 * srcPlanW t + r.1 * (2 * B_pos t) + B_pos t + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul r.2 (by omega : B_pos t + b.1 < 2 * B_pos t)
            have h1 := mul_add_lt_mul i.2 (show r.1 * (2 * B_pos t) + (B_pos t + b.1) < srcPlanW t by dsimp only [srcPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanSrc] at hp ⊢; omega⟩
      let edgeIdOut (t : Fin L) (i : Fin (S_st t.castSucc)) (d : Fin (D_out t)) : ℕ :=
        bitsToNat fun b : Fin (B_e t) =>
          x ⟨totBuf 0 + planOff t + i.1 * srcPlanW t + R_out t * (2 * B_pos t) + d.1 * (B_e t + B_pos t) + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul d.2 (by omega : b.1 < B_e t + B_pos t)
            have h1 := mul_add_lt_mul i.2 (show R_out t * (2 * B_pos t) + (d.1 * (B_e t + B_pos t) + b.1) < srcPlanW t by
              dsimp only [srcPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanSrc] at hp ⊢; omega⟩
      let lenOut (t : Fin L) (i : Fin (S_st t.castSucc)) (d : Fin (D_out t)) : ℕ :=
        bitsToNat fun b : Fin (B_pos t) =>
          x ⟨totBuf 0 + planOff t + i.1 * srcPlanW t + R_out t * (2 * B_pos t) + d.1 * (B_e t + B_pos t) + B_e t + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul d.2 (by omega : B_e t + b.1 < B_e t + B_pos t)
            have h1 := mul_add_lt_mul i.2 (show R_out t * (2 * B_pos t) + (d.1 * (B_e t + B_pos t) + (B_e t + b.1)) < srcPlanW t by
              dsimp only [srcPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanSrc] at hp ⊢; omega⟩
      let edgeIdIn (t : Fin L) (j : Fin (S_st t.succ)) (d : Fin (D_in t)) : ℕ :=
        bitsToNat fun b : Fin (B_e t) =>
          x ⟨totBuf 0 + planOff t + totPlanSrc t + j.1 * dstPlanW t + d.1 * (B_e t + B_pos t) + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul d.2 (by omega : b.1 < B_e t + B_pos t)
            have h1 := mul_add_lt_mul j.2 (show d.1 * (B_e t + B_pos t) + b.1 < dstPlanW t by dsimp only [dstPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanDst] at hp ⊢; omega⟩
      let lenIn (t : Fin L) (j : Fin (S_st t.succ)) (d : Fin (D_in t)) : ℕ :=
        bitsToNat fun b : Fin (B_pos t) =>
          x ⟨totBuf 0 + planOff t + totPlanSrc t + j.1 * dstPlanW t + d.1 * (B_e t + B_pos t) + B_e t + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul d.2 (by omega : B_e t + b.1 < B_e t + B_pos t)
            have h1 := mul_add_lt_mul j.2 (show d.1 * (B_e t + B_pos t) + (B_e t + b.1) < dstPlanW t by dsimp only [dstPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanDst] at hp ⊢; omega⟩
      let dstRunLen (t : Fin L) (j : Fin (S_st t.succ)) (r : Fin (R_in t)) : ℕ :=
        bitsToNat fun b : Fin (B_pos t) =>
          x ⟨totBuf 0 + planOff t + totPlanSrc t + j.1 * dstPlanW t + D_in t * (B_e t + B_pos t) + r.1 * (2 * B_pos t) + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul r.2 (by omega : b.1 < 2 * B_pos t)
            have h1 := mul_add_lt_mul j.2 (show D_in t * (B_e t + B_pos t) + (r.1 * (2 * B_pos t) + b.1) < dstPlanW t by
              dsimp only [dstPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanDst] at hp ⊢; omega⟩
      let dstRunOutOff (t : Fin L) (j : Fin (S_st t.succ)) (r : Fin (R_in t)) : ℕ :=
        bitsToNat fun b : Fin (B_pos t) =>
          x ⟨totBuf 0 + planOff t + totPlanSrc t + j.1 * dstPlanW t + D_in t * (B_e t + B_pos t) + r.1 * (2 * B_pos t) + B_pos t + b.1, by
            have hp := hPlanOff t
            have h2 := mul_add_lt_mul r.2 (by omega : B_pos t + b.1 < 2 * B_pos t)
            have h1 := mul_add_lt_mul j.2 (show D_in t * (B_e t + B_pos t) + (r.1 * (2 * B_pos t) + (B_pos t + b.1)) < dstPlanW t by
              dsimp only [dstPlanW]; omega)
            dsimp only [totChainIn, stagePlanW, totPlanDst] at hp ⊢; omega⟩
      let actBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
        x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2, by
          have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
      let valBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
        x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2 + 1, by
          have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
      let prefSrc (t : Fin L) (i : Fin (S_st t.castSucc)) (r : Fin (R_out t)) : ℕ :=
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_out t) => r'.1 < r.1), srcRunLen t i r'
      let totSrc (t : Fin L) (i : Fin (S_st t.castSucc)) : ℕ := ∑ r : Fin (R_out t), srcRunLen t i r
      let prefOut (t : Fin L) (i : Fin (S_st t.castSucc)) (d : Fin (D_out t)) : ℕ :=
        ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_out t) => d'.1 < d.1), lenOut t i d'
      let totLenOut (t : Fin L) (i : Fin (S_st t.castSucc)) : ℕ := ∑ d : Fin (D_out t), lenOut t i d
      let prefIn (t : Fin L) (j : Fin (S_st t.succ)) (d : Fin (D_in t)) : ℕ :=
        ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_in t) => d'.1 < d.1), lenIn t j d'
      let totLenIn (t : Fin L) (j : Fin (S_st t.succ)) : ℕ := ∑ d : Fin (D_in t), lenIn t j d
      let prefDst (t : Fin L) (j : Fin (S_st t.succ)) (r : Fin (R_in t)) : ℕ :=
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_in t) => r'.1 < r.1), dstRunLen t j r'
      let totDst (t : Fin L) (j : Fin (S_st t.succ)) : ℕ := ∑ r : Fin (R_in t), dstRunLen t j r
      let validStage (t : Fin L) : Prop :=
        (∀ i₁ d₁ i₂ d₂, 0 < lenOut t i₁ d₁ → 0 < lenOut t i₂ d₂ →
          edgeIdOut t i₁ d₁ = edgeIdOut t i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
        (∀ j₁ d₁ j₂ d₂, 0 < lenIn t j₁ d₁ → 0 < lenIn t j₂ d₂ →
          edgeIdIn t j₁ d₁ = edgeIdIn t j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
        (∀ i : Fin (S_st t.castSucc),
          totSrc t i = totLenOut t i ∧ totLenOut t i ≤ cap_st t.castSucc i ∧
          (∀ (r : Fin (R_out t)) (q : ℕ), q < srcRunLen t i r →
            srcRunDstOff t i r + q < totLenOut t i) ∧
          (∀ (r₁ r₂ : Fin (R_out t)) (q₁ q₂ : ℕ),
            q₁ < srcRunLen t i r₁ → q₂ < srcRunLen t i r₂ →
            srcRunDstOff t i r₁ + q₁ = srcRunDstOff t i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
        (∀ i d, 0 < lenOut t i d →
          ∃ j d', 0 < lenIn t j d' ∧
            edgeIdIn t j d' = edgeIdOut t i d ∧ lenIn t j d' = lenOut t i d) ∧
        (∀ j d', 0 < lenIn t j d' →
          ∃ i d, 0 < lenOut t i d ∧
            edgeIdOut t i d = edgeIdIn t j d' ∧ lenOut t i d = lenIn t j d') ∧
        (∀ j : Fin (S_st t.succ),
          totDst t j = totLenIn t j ∧ totLenIn t j ≤ cap_st t.succ j ∧
          (∀ (r : Fin (R_in t)) (q : ℕ), q < dstRunLen t j r →
            dstRunOutOff t j r + q < totLenIn t j) ∧
          (∀ (r₁ r₂ : Fin (R_in t)) (q₁ q₂ : ℕ),
            q₁ < dstRunLen t j r₁ → q₂ < dstRunLen t j r₂ →
            dstRunOutOff t j r₁ + q₁ = dstRunOutOff t j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
      let valMatchesStage (t : Fin L)
          (vSrc : ∀ i : Fin (S_st t.castSucc), Fin (cap_st t.castSucc i) → Bool)
          (vDst : ∀ j : Fin (S_st t.succ), Fin (cap_st t.succ j) → Bool) : Prop :=
        (∀ (j : Fin (S_st t.succ)) (pos : Fin (cap_st t.succ j)),
          ¬ (pos.1 < totDst t j) → vDst j pos = false) ∧
        (∀ (i : Fin (S_st t.castSucc)) (r_s : Fin (R_out t)) (q_s : ℕ),
          q_s < srcRunLen t i r_s →
          ∀ (d : Fin (D_out t)), prefOut t i d ≤ srcRunDstOff t i r_s + q_s →
            srcRunDstOff t i r_s + q_s < prefOut t i d + lenOut t i d →
          ∀ (j : Fin (S_st t.succ)) (d' : Fin (D_in t)),
            0 < lenIn t j d' → edgeIdIn t j d' = edgeIdOut t i d →
          ∀ (r_d : Fin (R_in t)) (q_d : ℕ), q_d < dstRunLen t j r_d →
            prefDst t j r_d + q_d =
              prefIn t j d' + (srcRunDstOff t i r_s + q_s - prefOut t i d) →
          ∃ (h1 : dstRunOutOff t j r_d + q_d < cap_st t.succ j)
            (h2 : prefSrc t i r_s + q_s < cap_st t.castSucc i),
            vDst j ⟨dstRunOutOff t j r_d + q_d, h1⟩ =
              vSrc i ⟨prefSrc t i r_s + q_s, h2⟩)
      validStage s →
      (∀ y : Fin (stageInW s) → Bool,
        let fAS (i : Fin (S_st s.castSucc)) (pos : Fin (cap_st s.castSucc i)) :=
          y ⟨bufOff s.castSucc i + pos.1 * 2, by have := hBufOff s.castSucc i; dsimp only [stageInW]; omega⟩
        let fVS (i : Fin (S_st s.castSucc)) (pos : Fin (cap_st s.castSucc i)) :=
          y ⟨bufOff s.castSucc i + pos.1 * 2 + 1, by have := hBufOff s.castSucc i; dsimp only [stageInW]; omega⟩
        let fSRL (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) := bitsToNat fun b : Fin (B_pos s) =>
          y ⟨totBuf s.castSucc + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + b.1, by
            have h2 := mul_add_lt_mul r.2 (by omega : b.1 < 2 * B_pos s)
            have h1 := mul_add_lt_mul i.2 (show r.1 * (2 * B_pos s) + b.1 < srcPlanW s by dsimp only [srcPlanW]; omega)
            dsimp only [stageInW, totPlanSrc]; omega⟩
        let fSRD (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) := bitsToNat fun b : Fin (B_pos s) =>
          y ⟨totBuf s.castSucc + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + B_pos s + b.1, by
            have h2 := mul_add_lt_mul r.2 (by omega : B_pos s + b.1 < 2 * B_pos s)
            have h1 := mul_add_lt_mul i.2 (show r.1 * (2 * B_pos s) + (B_pos s + b.1) < srcPlanW s by dsimp only [srcPlanW]; omega)
            dsimp only [stageInW, totPlanSrc]; omega⟩
        let fEO (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) := bitsToNat fun b : Fin (B_e s) =>
          y ⟨totBuf s.castSucc + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + b.1, by
            have h2 := mul_add_lt_mul d.2 (by omega : b.1 < B_e s + B_pos s)
            have h1 := mul_add_lt_mul i.2 (show R_out s * (2 * B_pos s) + (d.1 * (B_e s + B_pos s) + b.1) < srcPlanW s by
              dsimp only [srcPlanW]; omega)
            dsimp only [stageInW, totPlanSrc]; omega⟩
        let fLO (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) := bitsToNat fun b : Fin (B_pos s) =>
          y ⟨totBuf s.castSucc + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
            have h2 := mul_add_lt_mul d.2 (by omega : B_e s + b.1 < B_e s + B_pos s)
            have h1 := mul_add_lt_mul i.2 (show R_out s * (2 * B_pos s) + (d.1 * (B_e s + B_pos s) + (B_e s + b.1)) < srcPlanW s by
              dsimp only [srcPlanW]; omega)
            dsimp only [stageInW, totPlanSrc]; omega⟩
        let fEI (j : Fin (S_st s.succ)) (d : Fin (D_in s)) := bitsToNat fun b : Fin (B_e s) =>
          y ⟨totBuf s.castSucc + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + b.1, by
            have h2 := mul_add_lt_mul d.2 (by omega : b.1 < B_e s + B_pos s)
            have h1 := mul_add_lt_mul j.2 (show d.1 * (B_e s + B_pos s) + b.1 < dstPlanW s by dsimp only [dstPlanW]; omega)
            dsimp only [stageInW, totPlanDst]; omega⟩
        let fLI (j : Fin (S_st s.succ)) (d : Fin (D_in s)) := bitsToNat fun b : Fin (B_pos s) =>
          y ⟨totBuf s.castSucc + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
            have h2 := mul_add_lt_mul d.2 (by omega : B_e s + b.1 < B_e s + B_pos s)
            have h1 := mul_add_lt_mul j.2 (show d.1 * (B_e s + B_pos s) + (B_e s + b.1) < dstPlanW s by dsimp only [dstPlanW]; omega)
            dsimp only [stageInW, totPlanDst]; omega⟩
        let fDRL (j : Fin (S_st s.succ)) (r : Fin (R_in s)) := bitsToNat fun b : Fin (B_pos s) =>
          y ⟨totBuf s.castSucc + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + b.1, by
            have h2 := mul_add_lt_mul r.2 (by omega : b.1 < 2 * B_pos s)
            have h1 := mul_add_lt_mul j.2 (show D_in s * (B_e s + B_pos s) + (r.1 * (2 * B_pos s) + b.1) < dstPlanW s by
              dsimp only [dstPlanW]; omega)
            dsimp only [stageInW, totPlanDst]; omega⟩
        let fDRO (j : Fin (S_st s.succ)) (r : Fin (R_in s)) := bitsToNat fun b : Fin (B_pos s) =>
          y ⟨totBuf s.castSucc + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + B_pos s + b.1, by
            have h2 := mul_add_lt_mul r.2 (by omega : B_pos s + b.1 < 2 * B_pos s)
            have h1 := mul_add_lt_mul j.2 (show D_in s * (B_e s + B_pos s) + (r.1 * (2 * B_pos s) + (B_pos s + b.1)) < dstPlanW s by
              dsimp only [dstPlanW]; omega)
            dsimp only [stageInW, totPlanDst]; omega⟩
        let fAD (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j)) :=
          y ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2, by
            have := hBufOff s.succ j; dsimp only [stageInW]; omega⟩
        let fVD (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j)) :=
          y ⟨totBuf s.castSucc + totPlanSrc s + totPlanDst s + bufOff s.succ j + pos.1 * 2 + 1, by
            have := hBufOff s.succ j; dsimp only [stageInW]; omega⟩
        let fpSrc (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_out s) => r'.1 < r.1), fSRL i r'
        let ftSrc (i : Fin (S_st s.castSucc)) := ∑ r : Fin (R_out s), fSRL i r
        let fpOut (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_out s) => d'.1 < d.1), fLO i d'
        let ftOut (i : Fin (S_st s.castSucc)) := ∑ d : Fin (D_out s), fLO i d
        let fpIn (j : Fin (S_st s.succ)) (d : Fin (D_in s)) := ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_in s) => d'.1 < d.1), fLI j d'
        let ftIn (j : Fin (S_st s.succ)) := ∑ d : Fin (D_in s), fLI j d
        let fpDst (j : Fin (S_st s.succ)) (r : Fin (R_in s)) := ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_in s) => r'.1 < r.1), fDRL j r'
        let ftDst (j : Fin (S_st s.succ)) := ∑ r : Fin (R_in s), fDRL j r
        (((∀ i₁ d₁ i₂ d₂, 0 < fLO i₁ d₁ → 0 < fLO i₂ d₂ → fEO i₁ d₁ = fEO i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
          (∀ j₁ d₁ j₂ d₂, 0 < fLI j₁ d₁ → 0 < fLI j₂ d₂ → fEI j₁ d₁ = fEI j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
          (∀ i : Fin (S_st s.castSucc), ftSrc i = ftOut i ∧ ftOut i ≤ cap_st s.castSucc i ∧
            (∀ (r : Fin (R_out s)) (q : ℕ), q < fSRL i r → fSRD i r + q < ftOut i) ∧
            (∀ (r₁ r₂ : Fin (R_out s)) (q₁ q₂ : ℕ), q₁ < fSRL i r₁ → q₂ < fSRL i r₂ →
              fSRD i r₁ + q₁ = fSRD i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
          (∀ i d, 0 < fLO i d → ∃ j d', 0 < fLI j d' ∧ fEI j d' = fEO i d ∧ fLI j d' = fLO i d) ∧
          (∀ j d', 0 < fLI j d' → ∃ i d, 0 < fLO i d ∧ fEO i d = fEI j d' ∧ fLO i d = fLI j d') ∧
          (∀ j : Fin (S_st s.succ), ftDst j = ftIn j ∧ ftIn j ≤ cap_st s.succ j ∧
            (∀ (r : Fin (R_in s)) (q : ℕ), q < fDRL j r → fDRO j r + q < ftIn j) ∧
            (∀ (r₁ r₂ : Fin (R_in s)) (q₁ q₂ : ℕ), q₁ < fDRL j r₁ → q₂ < fDRL j r₂ →
              fDRO j r₁ + q₁ = fDRO j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))) →
         N_st.eval y =
           if (∀ i pos, fAS i pos = decide (pos.1 < ftSrc i)) ∧
              (∀ j pos, fAD j pos = decide (pos.1 < ftDst j)) ∧
              ((∀ (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j)), ¬ (pos.1 < ftDst j) → fVD j pos = false) ∧
               (∀ (i : Fin (S_st s.castSucc)) (r_s : Fin (R_out s)) (q_s : ℕ), q_s < fSRL i r_s →
                 ∀ (d : Fin (D_out s)), fpOut i d ≤ fSRD i r_s + q_s → fSRD i r_s + q_s < fpOut i d + fLO i d →
                 ∀ (j : Fin (S_st s.succ)) (d' : Fin (D_in s)), 0 < fLI j d' → fEI j d' = fEO i d →
                 ∀ (r_d : Fin (R_in s)) (q_d : ℕ), q_d < fDRL j r_d →
                   fpDst j r_d + q_d = fpIn j d' + (fSRD i r_s + q_s - fpOut i d) →
                 ∃ (h1 : fDRO j r_d + q_d < cap_st s.succ j) (h2 : fpSrc i r_s + q_s < cap_st s.castSucc i),
                   fVD j ⟨fDRO j r_d + q_d, h1⟩ = fVS i ⟨fpSrc i r_s + q_s, h2⟩))
           then 1 else 0)) →
      N_st.eval (fun p => Sum.elim assign x (wireCh s p)) =
        if (∀ i pos, chainStageAct S_st cap_st actBuf0 actBufL assign s.castSucc i pos = decide (pos.1 < totSrc s i)) ∧
           (∀ j pos, chainStageAct S_st cap_st actBuf0 actBufL assign s.succ j pos = decide (pos.1 < totDst s j)) ∧
           valMatchesStage s
             (chainStageVal S_st cap_st valBuf0 valBufL assign s.castSucc)
             (chainStageVal S_st cap_st valBuf0 valBufL assign s.succ)
        then 1 else 0 := by
  intro totBuf bufOff srcPlanW dstPlanW totPlanSrc totPlanDst stagePlanW planOff
    totPlans totChainIn stageInW wireCh s N_st x assign
    hBufOff hPlanOff actBuf0 valBuf0 srcRunLen srcRunDstOff edgeIdOut lenOut
    edgeIdIn lenIn dstRunLen dstRunOutOff actBufL valBufL prefSrc totSrc prefOut totLenOut
    prefIn totLenIn prefDst totDst validStage valMatchesStage hValid hStageEval
  have hPlanBit : ∀ (off : ℕ) (hoff : off < totPlanSrc s + totPlanDst s)
      (h1 : totBuf s.castSucc + off < stageInW s)
      (h2 : totBuf 0 + planOff s + off < totChainIn),
      Sum.elim assign x (wireCh s ⟨totBuf s.castSucc + off, h1⟩) = x ⟨totBuf 0 + planOff s + off, h2⟩ :=
    (chain_wire_decode (K := K) L hL S_st cap_st
      totBuf (fun _ => rfl) bufOff (fun _ _ => rfl) totPlanSrc totPlanDst
      stagePlanW planOff (fun _ => rfl) (fun _ => rfl)
      totPlans totChainIn rfl rfl stageInW (fun _ => rfl) assign x).2.1 s
  have hSrcDec := fun i pos hlt1 hlt2 => chain_src_buf_decode hL S_st cap_st
    totBuf (fun _ => rfl) bufOff (fun _ _ => rfl) totPlanSrc totPlanDst
    stagePlanW planOff (fun _ => rfl) (fun _ => rfl)
    totPlans totChainIn rfl rfl stageInW (fun _ => rfl) assign x s i pos hlt1 hlt2
  have hDstDec := fun j pos hlt1 hlt2 => chain_dst_buf_decode hL S_st cap_st
    totBuf (fun _ => rfl) bufOff (fun _ _ => rfl) totPlanSrc totPlanDst
    stagePlanW planOff (fun _ => rfl) (fun _ => rfl)
    totPlans totChainIn rfl rfl stageInW (fun _ => rfl) assign x s j pos hlt1 hlt2
  generalize hy : (fun p => Sum.elim assign x (wireCh s p)) = y
  have hPlanEq : ∀ (W off : ℕ) (hoff : ∀ b : Fin W, off + b.1 < totPlanSrc s + totPlanDst s)
      (f1 : Fin W → Fin (stageInW s)) (f2 : Fin W → Fin totChainIn),
      (∀ b, (f1 b).1 = totBuf s.castSucc + (off + b.1)) →
      (∀ b, (f2 b).1 = totBuf 0 + planOff s + (off + b.1)) →
      bitsToNat (fun b => y (f1 b)) = bitsToNat (fun b => x (f2 b)) :=
    fun W off hoff f1 f2 hf1 hf2 => chain_plan_bits_eq y x
      (fun b h1 h2 => by rw [← hy]; exact hPlanBit (off + b.1) (hoff b) h1 h2) f1 f2 hf1 hf2
  refine decode_stage_eval (S_st s.castSucc) (S_st s.succ) (cap_st s.castSucc) (cap_st s.succ)
    (R_out s) (R_in s) (D_out s) (D_in s) (B_e s) (B_pos s) N_st y
    (chainStageAct S_st cap_st actBuf0 actBufL assign s.castSucc)
    (chainStageVal S_st cap_st valBuf0 valBufL assign s.castSucc)
    (chainStageAct S_st cap_st actBuf0 actBufL assign s.succ)
    (chainStageVal S_st cap_st valBuf0 valBufL assign s.succ)
    (srcRunLen s) (srcRunDstOff s) (edgeIdOut s) (lenOut s)
    (edgeIdIn s) (lenIn s) (dstRunLen s) (dstRunOutOff s)
    hValid (hStageEval y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i pos; dsimp only; rw [← hy]
    exact (hSrcDec i pos _ (by have := hBufOff s.castSucc i; dsimp only [stageInW]; omega)).1
  · intro i pos; dsimp only; rw [← hy]
    exact (hSrcDec i pos (by have := hBufOff s.castSucc i; dsimp only [stageInW]; omega) _).2
  · intro j pos; dsimp only; rw [← hy]
    exact (hDstDec j pos _ (by have := hBufOff s.succ j; dsimp only [stageInW]; omega)).1
  · intro j pos; dsimp only; rw [← hy]
    exact (hDstDec j pos (by have := hBufOff s.succ j; dsimp only [stageInW]; omega) _).2
  · intro i r; dsimp only [srcRunLen]
    refine hPlanEq (B_pos s) (i.1 * srcPlanW s + r.1 * (2 * B_pos s))
      (fun b => by
        have h2 := mul_add_lt_mul r.2 (by omega : b.1 < 2 * B_pos s)
        have h1 := mul_add_lt_mul i.2 (show r.1 * (2 * B_pos s) + b.1 < srcPlanW s by dsimp only [srcPlanW]; omega)
        dsimp only [totPlanSrc]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, srcPlanW]; omega)) (fun b => fin_val_eq (by omega))
  · intro i r; dsimp only [srcRunDstOff]
    refine hPlanEq (B_pos s) (i.1 * srcPlanW s + r.1 * (2 * B_pos s) + B_pos s)
      (fun b => by
        have h2 := mul_add_lt_mul r.2 (by omega : B_pos s + b.1 < 2 * B_pos s)
        have h1 := mul_add_lt_mul i.2 (show r.1 * (2 * B_pos s) + (B_pos s + b.1) < srcPlanW s by dsimp only [srcPlanW]; omega)
        dsimp only [totPlanSrc]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, srcPlanW]; omega)) (fun b => fin_val_eq (by omega))
  · intro i d; dsimp only [edgeIdOut]
    refine hPlanEq (B_e s) (i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s))
      (fun b => by
        have h2 := mul_add_lt_mul d.2 (by omega : b.1 < B_e s + B_pos s)
        have h1 := mul_add_lt_mul i.2 (show R_out s * (2 * B_pos s) + (d.1 * (B_e s + B_pos s) + b.1) < srcPlanW s by
          dsimp only [srcPlanW]; omega)
        dsimp only [totPlanSrc]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, srcPlanW]; omega)) (fun b => fin_val_eq (by omega))
  · intro i d; dsimp only [lenOut]
    refine hPlanEq (B_pos s) (i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + B_e s)
      (fun b => by
        have h2 := mul_add_lt_mul d.2 (by omega : B_e s + b.1 < B_e s + B_pos s)
        have h1 := mul_add_lt_mul i.2 (show R_out s * (2 * B_pos s) + (d.1 * (B_e s + B_pos s) + (B_e s + b.1)) < srcPlanW s by
          dsimp only [srcPlanW]; omega)
        dsimp only [totPlanSrc]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, srcPlanW]; omega)) (fun b => fin_val_eq (by omega))
  · intro j d; dsimp only [edgeIdIn]
    refine hPlanEq (B_e s) (totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s))
      (fun b => by
        have h2 := mul_add_lt_mul d.2 (by omega : b.1 < B_e s + B_pos s)
        have h1 := mul_add_lt_mul j.2 (show d.1 * (B_e s + B_pos s) + b.1 < dstPlanW s by dsimp only [dstPlanW]; omega)
        dsimp only [totPlanDst]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, totPlanSrc, srcPlanW, dstPlanW]; omega)) (fun b => fin_val_eq (by omega))
  · intro j d; dsimp only [lenIn]
    refine hPlanEq (B_pos s) (totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + B_e s)
      (fun b => by
        have h2 := mul_add_lt_mul d.2 (by omega : B_e s + b.1 < B_e s + B_pos s)
        have h1 := mul_add_lt_mul j.2 (show d.1 * (B_e s + B_pos s) + (B_e s + b.1) < dstPlanW s by dsimp only [dstPlanW]; omega)
        dsimp only [totPlanDst]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, totPlanSrc, srcPlanW, dstPlanW]; omega)) (fun b => fin_val_eq (by omega))
  · intro j r; dsimp only [dstRunLen]
    refine hPlanEq (B_pos s) (totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s))
      (fun b => by
        have h2 := mul_add_lt_mul r.2 (by omega : b.1 < 2 * B_pos s)
        have h1 := mul_add_lt_mul j.2 (show D_in s * (B_e s + B_pos s) + (r.1 * (2 * B_pos s) + b.1) < dstPlanW s by
          dsimp only [dstPlanW]; omega)
        dsimp only [totPlanDst]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, totPlanSrc, srcPlanW, dstPlanW]; omega)) (fun b => fin_val_eq (by omega))
  · intro j r; dsimp only [dstRunOutOff]
    refine hPlanEq (B_pos s) (totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + B_pos s)
      (fun b => by
        have h2 := mul_add_lt_mul r.2 (by omega : B_pos s + b.1 < 2 * B_pos s)
        have h1 := mul_add_lt_mul j.2 (show D_in s * (B_e s + B_pos s) + (r.1 * (2 * B_pos s) + (B_pos s + b.1)) < dstPlanW s by
          dsimp only [dstPlanW]; omega)
        dsimp only [totPlanDst]; omega)
      _ _ (fun b => fin_val_eq (by dsimp only [totBuf, totPlanSrc, srcPlanW, dstPlanW]; omega)) (fun b => fin_val_eq (by omega))

private lemma extForwardChain_exists {K : Type} [Field K]
    (a : ℕ) (C_rt ζ : ℝ) (ha : 2 ≤ a) (hCrt : 0 < C_rt) (hζ : 0 < ζ)
    (hBij : ∀ (N_src N_dst w : ℕ),
      let M : ℕ := max 1 (max N_src N_dst)
      let h_c : ℕ := max 1 (Nat.clog 2 M)
      h_c ^ a ≤ w + 1 →
      let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
        let act_out (i : Fin N_src) : Bool :=
          input ⟨i.1 * (w + 1), by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
          input ⟨i.1 * (w + 1) + 1 + b.1, by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let act_in (j : Fin N_dst) : Bool :=
          input ⟨(N_src + j.1) * (w + 1), by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
          input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
            ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
      (netVol K activeBijFun : ℝ) ≤
        C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ)
    (L : ℕ) (hL : 1 ≤ L)
    (S_st : Fin (L + 1) → ℕ)
    (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
    (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : Fin L → ℕ)
    (hw : ∀ s : Fin L, 1 ≤ w_chk s)
    (hBsOut : ∀ s : Fin L, D_out s ≤ 2 ^ B_s_out s)
    (hBsIn : ∀ s : Fin L, D_in s ≤ 2 ^ B_s_in s)
    (hBpSrc : ∀ (s : Fin L) (i : Fin (S_st s.castSucc)),
      cap_st s.castSucc i + w_chk s + D_out s < 2 ^ B_pos s)
    (hBpDst : ∀ (s : Fin L) (j : Fin (S_st s.succ)),
      cap_st s.succ j + w_chk s + D_in s < 2 ^ B_pos s)
    (hWide : ∀ s : Fin L,
      let K_out (i : Fin (S_st s.castSucc)) : ℕ := (cap_st s.castSucc i + w_chk s - 1) / w_chk s + D_out s
      let K_in (j : Fin (S_st s.succ)) : ℕ := (cap_st s.succ j + w_chk s - 1) / w_chk s + D_in s
      let N_src_chk : ℕ := ∑ i : Fin (S_st s.castSucc), K_out i
      let N_dst_chk : ℕ := ∑ j : Fin (S_st s.succ), K_in j
      let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
      let h_st : ℕ := max 1 (Nat.clog 2 M_st)
      h_st ^ a ≤ B_e s + 2 * B_pos s + w_chk s + 1) :
    let K_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
      (cap_st s.castSucc i + w_chk s - 1) / w_chk s + D_out s
    let K_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
      (cap_st s.succ j + w_chk s - 1) / w_chk s + D_in s
    let N_src_chk (s : Fin L) : ℕ := ∑ i : Fin (S_st s.castSucc), K_out s i
    let N_dst_chk (s : Fin L) : ℕ := ∑ j : Fin (S_st s.succ), K_in s j
    let M_st (s : Fin L) : ℕ := max 1 (max (N_src_chk s) (N_dst_chk s))
    let h_st (s : Fin L) : ℕ := max 1 (Nat.clog 2 (M_st s))
    let totBuf (s : Fin (L + 1)) : ℕ := ∑ i : Fin (S_st s), 2 * cap_st s i
    let bufOff (s : Fin (L + 1)) (i : Fin (S_st s)) : ℕ :=
      ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i'
    let srcPlanW (s : Fin L) : ℕ := R_out s * (2 * B_pos s) + D_out s * (B_e s + B_pos s)
    let dstPlanW (s : Fin L) : ℕ := D_in s * (B_e s + B_pos s) + R_in s * (2 * B_pos s)
    let totPlanSrc (s : Fin L) : ℕ := S_st s.castSucc * srcPlanW s
    let totPlanDst (s : Fin L) : ℕ := S_st s.succ * dstPlanW s
    let stagePlanW (s : Fin L) : ℕ := totPlanSrc s + totPlanDst s
    let planOff (s : Fin L) : ℕ :=
      ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s'
    let totPlans : ℕ := ∑ s : Fin L, stagePlanW s
    let totChainIn : ℕ := totBuf 0 + totPlans + totBuf (Fin.last L)
    let k_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
      max 1 (Nat.clog 2 (D_out s + cap_st s.castSucc i + K_out s i * w_chk s))
    let k_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
      max 1 (Nat.clog 2 (D_in s + cap_st s.succ j + K_in s j * w_chk s))
    let k_chk_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
      max 1 (Nat.clog 2 (D_out s + K_out s i))
    let k_chk_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
      max 1 (Nat.clog 2 (D_in s + K_in s j))
    let k_rr_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
      max 1 (Nat.clog 2 (R_out s + 2 * cap_st s.castSucc i))
    let k_rr_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
      max 1 (Nat.clog 2 (R_in s + 2 * cap_st s.succ j))
    let stageInW (s : Fin L) : ℕ :=
      totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ
    ∃ N_chain : TensorNet K totChainIn,
      N_chain.isTrivalent ∧
      (∀ x : Fin totChainIn → Bool,
        let hBufOff : ∀ (s : Fin (L + 1)) (i : Fin (S_st s)),
            bufOff s i + 2 * cap_st s i ≤ totBuf s := fun s i =>
          prefSum_add_le (fun i' : Fin (S_st s) => 2 * cap_st s i') i
        let hPlanOff : ∀ s : Fin L, planOff s + stagePlanW s ≤ totPlans := fun s =>
          prefSum_add_le stagePlanW s
        let actBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
          x ⟨bufOff 0 i + pos.1 * 2, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
        let valBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
          x ⟨bufOff 0 i + pos.1 * 2 + 1, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
        let srcRunLen (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
          bitsToNat fun b : Fin (B_pos s) =>
            x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + b.1, by
              have hp := hPlanOff s
              have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
        let srcRunDstOff (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
          bitsToNat fun b : Fin (B_pos s) =>
            x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + B_pos s + b.1, by
              have hp := hPlanOff s
              have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
        let edgeIdOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
          bitsToNat fun b : Fin (B_e s) =>
            x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + b.1, by
              have hp := hPlanOff s
              have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
        let lenOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
          bitsToNat fun b : Fin (B_pos s) =>
            x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
              have hp := hPlanOff s
              have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
        let edgeIdIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
          bitsToNat fun b : Fin (B_e s) =>
            x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + b.1, by
              have hp := hPlanOff s
              have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
        let lenIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
          bitsToNat fun b : Fin (B_pos s) =>
            x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
              have hp := hPlanOff s
              have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
        let dstRunLen (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
          bitsToNat fun b : Fin (B_pos s) =>
            x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + b.1, by
              have hp := hPlanOff s
              have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
        let dstRunOutOff (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
          bitsToNat fun b : Fin (B_pos s) =>
            x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + B_pos s + b.1, by
              have hp := hPlanOff s
              have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h2
              dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
        let actBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
          x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2, by
            have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
        let valBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
          x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2 + 1, by
            have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
        let prefSrc (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
          ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_out s) => r'.1 < r.1), srcRunLen s i r'
        let totSrc (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ := ∑ r : Fin (R_out s), srcRunLen s i r
        let prefOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
          ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_out s) => d'.1 < d.1), lenOut s i d'
        let totLenOut (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ := ∑ d : Fin (D_out s), lenOut s i d
        let prefIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
          ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_in s) => d'.1 < d.1), lenIn s j d'
        let totLenIn (s : Fin L) (j : Fin (S_st s.succ)) : ℕ := ∑ d : Fin (D_in s), lenIn s j d
        let prefDst (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
          ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_in s) => r'.1 < r.1), dstRunLen s j r'
        let totDst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ := ∑ r : Fin (R_in s), dstRunLen s j r
        let validStage (s : Fin L) : Prop :=
          (∀ i₁ d₁ i₂ d₂, 0 < lenOut s i₁ d₁ → 0 < lenOut s i₂ d₂ →
            edgeIdOut s i₁ d₁ = edgeIdOut s i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
          (∀ j₁ d₁ j₂ d₂, 0 < lenIn s j₁ d₁ → 0 < lenIn s j₂ d₂ →
            edgeIdIn s j₁ d₁ = edgeIdIn s j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
          (∀ i : Fin (S_st s.castSucc),
            totSrc s i = totLenOut s i ∧ totLenOut s i ≤ cap_st s.castSucc i ∧
            (∀ (r : Fin (R_out s)) (q : ℕ), q < srcRunLen s i r →
              srcRunDstOff s i r + q < totLenOut s i) ∧
            (∀ (r₁ r₂ : Fin (R_out s)) (q₁ q₂ : ℕ),
              q₁ < srcRunLen s i r₁ → q₂ < srcRunLen s i r₂ →
              srcRunDstOff s i r₁ + q₁ = srcRunDstOff s i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
          (∀ i d, 0 < lenOut s i d →
            ∃ j d', 0 < lenIn s j d' ∧
              edgeIdIn s j d' = edgeIdOut s i d ∧ lenIn s j d' = lenOut s i d) ∧
          (∀ j d', 0 < lenIn s j d' →
            ∃ i d, 0 < lenOut s i d ∧
              edgeIdOut s i d = edgeIdIn s j d' ∧ lenOut s i d = lenIn s j d') ∧
          (∀ j : Fin (S_st s.succ),
            totDst s j = totLenIn s j ∧ totLenIn s j ≤ cap_st s.succ j ∧
            (∀ (r : Fin (R_in s)) (q : ℕ), q < dstRunLen s j r →
              dstRunOutOff s j r + q < totLenIn s j) ∧
            (∀ (r₁ r₂ : Fin (R_in s)) (q₁ q₂ : ℕ),
              q₁ < dstRunLen s j r₁ → q₂ < dstRunLen s j r₂ →
              dstRunOutOff s j r₁ + q₁ = dstRunOutOff s j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
        let valMatchesStage (s : Fin L)
            (vSrc : ∀ i : Fin (S_st s.castSucc), Fin (cap_st s.castSucc i) → Bool)
            (vDst : ∀ j : Fin (S_st s.succ), Fin (cap_st s.succ j) → Bool) : Prop :=
          (∀ (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j)),
            ¬ (pos.1 < totDst s j) → vDst j pos = false) ∧
          (∀ (i : Fin (S_st s.castSucc)) (r_s : Fin (R_out s)) (q_s : ℕ),
            q_s < srcRunLen s i r_s →
            ∀ (d : Fin (D_out s)), prefOut s i d ≤ srcRunDstOff s i r_s + q_s →
              srcRunDstOff s i r_s + q_s < prefOut s i d + lenOut s i d →
            ∀ (j : Fin (S_st s.succ)) (d' : Fin (D_in s)),
              0 < lenIn s j d' → edgeIdIn s j d' = edgeIdOut s i d →
            ∀ (r_d : Fin (R_in s)) (q_d : ℕ), q_d < dstRunLen s j r_d →
              prefDst s j r_d + q_d =
                prefIn s j d' + (srcRunDstOff s i r_s + q_s - prefOut s i d) →
            ∃ (h1 : dstRunOutOff s j r_d + q_d < cap_st s.succ j)
              (h2 : prefSrc s i r_s + q_s < cap_st s.castSucc i),
              vDst j ⟨dstRunOutOff s j r_d + q_d, h1⟩ =
                vSrc i ⟨prefSrc s i r_s + q_s, h2⟩)
        (∀ s : Fin L, validStage s) →
        (∀ (s : Fin L) (hs : s.1 + 1 < L) (j : Fin (S_st s.succ)),
          totDst s j =
            totSrc ⟨s.1 + 1, hs⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) j)) →
        N_chain.eval x =
          if (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
                actBuf0 i pos =
                  decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
             (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
                actBufL j pos =
                  decide (pos.1 < totDst ⟨L - 1, by omega⟩
                    (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
             (∃ chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
                chainBuf 0 = valBuf0 ∧ chainBuf (Fin.last L) = valBufL ∧
                ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ))
          then 1 else 0) ∧
      (N_chain.size : ℝ) ≤
        (cEs : ℝ) *
          ∑ s : Fin L,
            ((((∑ i : Fin (S_st s.castSucc),
                  (2 ^ k_src s i * (k_src s i + 1) ^ 2 *
                      (B_s_out s + B_pos s + k_src s i + 2) +
                   2 ^ k_chk_out s i * (k_chk_out s i + 1) ^ 2 *
                      (B_e s + B_pos s + k_chk_out s i + 2) +
                   (D_out s + K_out s i + 1) * (B_pos s + 1) ^ 2 +
                   2 ^ k_rr_src s i * (k_rr_src s i + 1) ^ 2 *
                      (B_pos s + k_rr_src s i + 2)) +
                ∑ j : Fin (S_st s.succ),
                  (2 ^ k_dst s j * (k_dst s j + 1) ^ 2 *
                      (B_s_in s + B_pos s + k_dst s j + 2) +
                   2 ^ k_chk_in s j * (k_chk_in s j + 1) ^ 2 *
                      (B_e s + B_pos s + k_chk_in s j + 2) +
                   (D_in s + K_in s j + 1) * (B_pos s + 1) ^ 2 +
                   2 ^ k_rr_dst s j * (k_rr_dst s j + 1) ^ 2 *
                      (B_pos s + k_rr_dst s j + 2)) +
                stageInW s + 1 : ℕ) : ℝ) +
               C_rt * (M_st s : ℝ) *
                 ((B_e s + 2 * B_pos s + w_chk s + 1 : ℕ) : ℝ) * (h_st s : ℝ) ^ ζ)) := by
  intro K_out K_in N_src_chk N_dst_chk M_st h_st
    totBuf bufOff srcPlanW dstPlanW totPlanSrc totPlanDst stagePlanW planOff
    totPlans totChainIn k_src k_dst k_chk_out k_chk_in k_rr_src k_rr_dst stageInW
  let C_st : ℕ := cSt
  have hStageNet : ∀ s : Fin L, _ := fun s =>
    extForwardStage_exists (K := K) a C_rt ζ ha hCrt hζ hBij
      (S_st s.castSucc) (S_st s.succ) (cap_st s.castSucc) (cap_st s.succ)
      (R_out s) (R_in s) (D_out s) (D_in s) (w_chk s) (B_s_out s) (B_s_in s) (B_e s) (B_pos s)
      (hw s) (hBsOut s) (hBsIn s) (hBpSrc s) (hBpDst s) (hWide s)
  let N_s (s : Fin L) : TensorNet K (stageInW s) := Classical.choose (hStageNet s)
  have hTriv : ∀ s : Fin L, (N_s s).isTrivalent := fun s => (Classical.choose_spec (hStageNet s)).1
  let wireCh : ∀ s : Fin L, Fin (stageInW s) → ChainVar L S_st cap_st ⊕ Fin totChainIn :=
    chainWire L hL S_st cap_st totBuf (fun _ => rfl) bufOff (fun _ _ => rfl)
      totPlanSrc totPlanDst stagePlanW planOff (fun _ => rfl) (fun _ => rfl)
      totPlans totChainIn rfl rfl stageInW (fun _ => rfl)
  obtain ⟨N_chain, hNT, hNE, hNS⟩ := compileTrivModNet (ChainVar L S_st cap_st) (Fin L)
    stageInW N_s hTriv wireCh
  refine ⟨N_chain, hNT, ?_, ?_⟩
  · intro x hBufOff hPlanOff actBuf0 valBuf0 srcRunLen srcRunDstOff edgeIdOut lenOut
      edgeIdIn lenIn dstRunLen dstRunOutOff actBufL valBufL prefSrc totSrc prefOut totLenOut
      prefIn totLenIn prefDst totDst validStage valMatchesStage hValidAll hConsist
    rw [hNE x]
    -- Unique chain starting from `valBuf0`
    have hUniq : ∃! cb : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
        cb 0 = valBuf0 ∧ ∀ s : Fin L, valMatchesStage s (cb s.castSucc) (cb s.succ) :=
      extForwardChain_unique L S_st cap_st valMatchesStage
        (fun s vSrc => extForwardStage_unique (S_st s.castSucc) (S_st s.succ)
          (cap_st s.castSucc) (cap_st s.succ) (R_out s) (R_in s) (D_out s) (D_in s)
          (srcRunLen s) (srcRunDstOff s) (edgeIdOut s) (lenOut s) (edgeIdIn s) (lenIn s)
          (dstRunLen s) (dstRunOutOff s)
          (hValidAll s).1 (hValidAll s).2.1 (hValidAll s).2.2.1 (hValidAll s).2.2.2.1
          (hValidAll s).2.2.2.2.1 (hValidAll s).2.2.2.2.2 vSrc)
        valBuf0
    let stageAct := chainStageAct S_st cap_st actBuf0 actBufL
    let stageVal := chainStageVal S_st cap_st valBuf0 valBufL
    -- Evaluate each stage `s : Fin L`
    have hEvalSt : ∀ (assign : ChainVar L S_st cap_st → Bool) (s : Fin L),
        (N_s s).eval (fun p => Sum.elim assign x (wireCh s p)) =
        if (∀ i pos, stageAct assign s.castSucc i pos = decide (pos.1 < totSrc s i)) ∧
           (∀ j pos, stageAct assign s.succ j pos = decide (pos.1 < totDst s j)) ∧
           valMatchesStage s (stageVal assign s.castSucc) (stageVal assign s.succ)
        then 1 else 0 := fun assign s =>
      extForwardChain_evalSt L hL S_st cap_st R_out R_in D_out D_in B_e B_pos
        s (N_s s) x assign (hValidAll s) (Classical.choose_spec (hStageNet s)).2.1
    refine (extForwardChain_sum_collapse L hL S_st cap_st actBuf0 valBuf0 actBufL valBufL
      totSrc totDst valMatchesStage hConsist hUniq
      (fun assign s => (N_s s).eval (fun p => Sum.elim assign x (wireCh s p)))
      (fun assign s => (hEvalSt assign s).trans (ite_dec_eq 1 0))).trans ?_
    exact ite_dec_eq 1 0
  · -- Size bound
    let rhs (s : Fin L) : ℝ :=
      (((∑ i : Fin (S_st s.castSucc),
            (2 ^ k_src s i * (k_src s i + 1) ^ 2 * (B_s_out s + B_pos s + k_src s i + 2) +
             2 ^ k_chk_out s i * (k_chk_out s i + 1) ^ 2 * (B_e s + B_pos s + k_chk_out s i + 2) +
             (D_out s + K_out s i + 1) * (B_pos s + 1) ^ 2 +
             2 ^ k_rr_src s i * (k_rr_src s i + 1) ^ 2 * (B_pos s + k_rr_src s i + 2)) +
          ∑ j : Fin (S_st s.succ),
            (2 ^ k_dst s j * (k_dst s j + 1) ^ 2 * (B_s_in s + B_pos s + k_dst s j + 2) +
             2 ^ k_chk_in s j * (k_chk_in s j + 1) ^ 2 * (B_e s + B_pos s + k_chk_in s j + 2) +
             (D_in s + K_in s j + 1) * (B_pos s + 1) ^ 2 +
             2 ^ k_rr_dst s j * (k_rr_dst s j + 1) ^ 2 * (B_pos s + k_rr_dst s j + 2)) +
          stageInW s + 1 : ℕ) : ℝ) +
         C_rt * (M_st s : ℝ) * ((B_e s + 2 * B_pos s + w_chk s + 1 : ℕ) : ℝ) * (h_st s : ℝ) ^ ζ)
    change (N_chain.size : ℝ) ≤ ((3 * C_st + 2 : ℕ) : ℝ) * _
    exact extForwardChain_size_helper L C_st hL S_st cap_st stagePlanW stageInW
      (fun s => (N_s s).size) N_chain.size rhs
      (fun s => by dsimp only [stageInW, totBuf, stagePlanW]; omega) hNS
      (fun s => (Classical.choose_spec (hStageNet s)).2.2)
      (fun s => by
        have h1 : (stageInW s : ℝ) ≤
            ((∑ i : Fin (S_st s.castSucc),
                (2 ^ k_src s i * (k_src s i + 1) ^ 2 * (B_s_out s + B_pos s + k_src s i + 2) +
                 2 ^ k_chk_out s i * (k_chk_out s i + 1) ^ 2 * (B_e s + B_pos s + k_chk_out s i + 2) +
                 (D_out s + K_out s i + 1) * (B_pos s + 1) ^ 2 +
                 2 ^ k_rr_src s i * (k_rr_src s i + 1) ^ 2 * (B_pos s + k_rr_src s i + 2)) +
              ∑ j : Fin (S_st s.succ),
                (2 ^ k_dst s j * (k_dst s j + 1) ^ 2 * (B_s_in s + B_pos s + k_dst s j + 2) +
                 2 ^ k_chk_in s j * (k_chk_in s j + 1) ^ 2 * (B_e s + B_pos s + k_chk_in s j + 2) +
                 (D_in s + K_in s j + 1) * (B_pos s + 1) ^ 2 +
                 2 ^ k_rr_dst s j * (k_rr_dst s j + 1) ^ 2 * (B_pos s + k_rr_dst s j + 2)) +
              stageInW s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        have h2 : (0 : ℝ) ≤ C_rt * (M_st s : ℝ) * ((B_e s + 2 * B_pos s + w_chk s + 1 : ℕ) : ℝ) * (h_st s : ℝ) ^ ζ :=
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCrt) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        dsimp only [rhs]; linarith)

private lemma part1_sharp_ext :
    (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
        (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
          (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ),
          1 ≤ w_chk →
          D_out ≤ 2 ^ B_s_out → D_in ≤ 2 ^ B_s_in →
          (∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos) →
          (∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos) →
          let K_out (i : Fin S_src) : ℕ := (cap_src i + w_chk - 1) / w_chk + D_out
          let K_in (j : Fin S_dst) : ℕ := (cap_dst j + w_chk - 1) / w_chk + D_in
          let N_src_chk : ℕ := ∑ i : Fin S_src, K_out i
          let N_dst_chk : ℕ := ∑ j : Fin S_dst, K_in j
          let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
          let h_st : ℕ := max 1 (Nat.clog 2 M_st)
          h_st ^ a ≤ B_e + 2 * B_pos + w_chk + 1 →
          let bufSrcOff (i : Fin S_src) : ℕ :=
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i'
          let totBufSrc : ℕ := ∑ i : Fin S_src, 2 * cap_src i
          let srcPlanW : ℕ := R_out * (2 * B_pos) + D_out * (B_e + B_pos)
          let totPlanSrc : ℕ := S_src * srcPlanW
          let dstPlanW : ℕ := D_in * (B_e + B_pos) + R_in * (2 * B_pos)
          let totPlanDst : ℕ := S_dst * dstPlanW
          let bufDstOff (j : Fin S_dst) : ℕ :=
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j'
          let totBufDst : ℕ := ∑ j : Fin S_dst, 2 * cap_dst j
          let totIn : ℕ := totBufSrc + totPlanSrc + totPlanDst + totBufDst
          let k_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
          let k_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
          let k_chk_out (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + K_out i))
          let k_chk_in (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + K_in j))
          let k_rr_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (R_out + 2 * cap_src i))
          let k_rr_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (R_in + 2 * cap_dst j))
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let hBufSrcOff : ∀ i : Fin S_src, bufSrcOff i + 2 * cap_src i ≤ totBufSrc := fun i => by
                have hsplit : totBufSrc =
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i') +
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), 2 * cap_src i') := by
                  dsimp only [totBufSrc]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : 2 * cap_src i ≤
                    ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), 2 * cap_src i' :=
                  Finset.single_le_sum (f := fun i' : Fin S_src => 2 * cap_src i')
                    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl _⟩)
                dsimp only [bufSrcOff]; omega
              let hBufDstOff : ∀ j : Fin S_dst, bufDstOff j + 2 * cap_dst j ≤ totBufDst := fun j => by
                have hsplit : totBufDst =
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j') +
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), 2 * cap_dst j') := by
                  dsimp only [totBufDst]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : 2 * cap_dst j ≤
                    ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), 2 * cap_dst j' :=
                  Finset.single_le_sum (f := fun j' : Fin S_dst => 2 * cap_dst j')
                    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_irrefl _⟩)
                dsimp only [bufDstOff]; omega
              let actBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨bufSrcOff i + pos.1 * 2, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
              let valBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨bufSrcOff i + pos.1 * 2 + 1, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
              let srcRunLen (i : Fin S_src) (r : Fin R_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let srcRunDstOff (i : Fin S_src) (r : Fin R_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + B_pos + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let dstRunLen (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let dstRunOutOff (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + B_pos + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let actBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2, by
                  have := hBufDstOff j; dsimp only [totIn]; omega⟩
              let valBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2 + 1, by
                  have := hBufDstOff j; dsimp only [totIn]; omega⟩
              let prefSrc (i : Fin S_src) (r : Fin R_out) : ℕ :=
                ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), srcRunLen i r'
              let totSrc (i : Fin S_src) : ℕ := ∑ r : Fin R_out, srcRunLen i r
              let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
              let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
              let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
              let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
              let prefDst (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), dstRunLen j r'
              let totDst (j : Fin S_dst) : ℕ := ∑ r : Fin R_in, dstRunLen j r
              let validPlan : Prop :=
                (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
                  edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
                (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
                  edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                (∀ i : Fin S_src,
                  totSrc i = totLenOut i ∧ totLenOut i ≤ cap_src i ∧
                  (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r → srcRunDstOff i r + q < totLenOut i) ∧
                  (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < srcRunLen i r₁ → q₂ < srcRunLen i r₂ →
                    srcRunDstOff i r₁ + q₁ = srcRunDstOff i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
                (∀ i d, 0 < lenOut i d →
                  ∃ j d', 0 < lenIn j d' ∧ edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d) ∧
                (∀ j d', 0 < lenIn j d' →
                  ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d') ∧
                (∀ j : Fin S_dst,
                  totDst j = totLenIn j ∧ totLenIn j ≤ cap_dst j ∧
                  (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r → dstRunOutOff j r + q < totLenIn j) ∧
                  (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < dstRunLen j r₁ → q₂ < dstRunLen j r₂ →
                    dstRunOutOff j r₁ + q₁ = dstRunOutOff j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
              let valMatchesStage
                  (vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
                  (vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool) : Prop :=
                (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → vDst j pos = false) ∧
                (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
                  ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
                    srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
                  ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
                  ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
                    prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
                  ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
                    vDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = vSrc i ⟨prefSrc i r_s + q_s, h2⟩)
              validPlan →
              (∀ vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool,
                ∃! vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool,
                  valMatchesStage vSrc vDst) ∧
              N.eval x =
                if (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
                   (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
                   valMatchesStage valBufSrc valBufDst
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (cEs : ℝ) *
                (((∑ i : Fin S_src,
                    (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
                     2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
                     (D_out + K_out i + 1) * (B_pos + 1) ^ 2 +
                     2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
                  ∑ j : Fin S_dst,
                    (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
                     2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
                     (D_in + K_in j + 1) * (B_pos + 1) ^ 2 +
                     2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) +
                  totIn + 1 : ℕ) : ℝ) +
                 C_rt * (M_st : ℝ) *
                   ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) := by
  intro K _ a C_rt ζ ha hCrt hζ hBij S_src S_dst cap_src cap_dst
    R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos hw hBsOut hBsIn hBpSrc hBpDst
    K_out K_in N_src_chk N_dst_chk M_st h_st hWide
    bufSrcOff totBufSrc srcPlanW totPlanSrc dstPlanW totPlanDst bufDstOff totBufDst
    totIn k_src k_dst k_chk_out k_chk_in k_rr_src k_rr_dst
  obtain ⟨N, hT, hE, hS⟩ := extForwardStage_exists (K := K) a C_rt ζ ha hCrt hζ hBij
    S_src S_dst cap_src cap_dst R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos
    hw hBsOut hBsIn hBpSrc hBpDst hWide
  refine ⟨N, hT, fun x hValid => ⟨?_, hE x hValid⟩, le_trans hS ?_⟩
  · intro vSrc
    exact extForwardStage_unique S_src S_dst cap_src cap_dst R_out R_in D_out D_in
      _ _ _ _ _ _ _ _ hValid.1 hValid.2.1 hValid.2.2.1 hValid.2.2.2.1 hValid.2.2.2.2.1 hValid.2.2.2.2.2 vSrc
  · have hCle : (cSt : ℝ) ≤ (cEs : ℝ) := by
      exact_mod_cast (show cSt ≤ cEs by dsimp only [cEs]; omega)
    have hNonneg : (0 : ℝ) ≤
        (((∑ i : Fin S_src,
            (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
             2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
             (D_out + K_out i + 1) * (B_pos + 1) ^ 2 +
             2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
          ∑ j : Fin S_dst,
            (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
             2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
             (D_in + K_in j + 1) * (B_pos + 1) ^ 2 +
             2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) +
          totIn + 1 : ℕ) : ℝ) +
         C_rt * (M_st : ℝ) * ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) :=
      add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCrt) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    exact mul_le_mul_of_nonneg_right hCle hNonneg

private lemma part2_sharp_ext :
    (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
      (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (L : ℕ) (hL : 1 ≤ L),
          ∀ (S_st : Fin (L + 1) → ℕ)
            (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
            (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : Fin L → ℕ),
            (∀ s : Fin L, 1 ≤ w_chk s) →
            (∀ s : Fin L, D_out s ≤ 2 ^ B_s_out s) →
            (∀ s : Fin L, D_in s ≤ 2 ^ B_s_in s) →
            (∀ (s : Fin L) (i : Fin (S_st s.castSucc)),
              cap_st s.castSucc i + w_chk s + D_out s < 2 ^ B_pos s) →
            (∀ (s : Fin L) (j : Fin (S_st s.succ)),
              cap_st s.succ j + w_chk s + D_in s < 2 ^ B_pos s) →
            let K_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              (cap_st s.castSucc i + w_chk s - 1) / w_chk s + D_out s
            let K_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              (cap_st s.succ j + w_chk s - 1) / w_chk s + D_in s
            let N_src_chk (s : Fin L) : ℕ := ∑ i : Fin (S_st s.castSucc), K_out s i
            let N_dst_chk (s : Fin L) : ℕ := ∑ j : Fin (S_st s.succ), K_in s j
            let M_st (s : Fin L) : ℕ := max 1 (max (N_src_chk s) (N_dst_chk s))
            let h_st (s : Fin L) : ℕ := max 1 (Nat.clog 2 (M_st s))
            (∀ s : Fin L, (h_st s) ^ a ≤ B_e s + 2 * B_pos s + w_chk s + 1) →
            let totBuf (s : Fin (L + 1)) : ℕ := ∑ i : Fin (S_st s), 2 * cap_st s i
            let bufOff (s : Fin (L + 1)) (i : Fin (S_st s)) : ℕ :=
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i'
            let srcPlanW (s : Fin L) : ℕ := R_out s * (2 * B_pos s) + D_out s * (B_e s + B_pos s)
            let dstPlanW (s : Fin L) : ℕ := D_in s * (B_e s + B_pos s) + R_in s * (2 * B_pos s)
            let totPlanSrc (s : Fin L) : ℕ := S_st s.castSucc * srcPlanW s
            let totPlanDst (s : Fin L) : ℕ := S_st s.succ * dstPlanW s
            let stagePlanW (s : Fin L) : ℕ := totPlanSrc s + totPlanDst s
            let planOff (s : Fin L) : ℕ :=
              ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s'
            let totPlans : ℕ := ∑ s : Fin L, stagePlanW s
            let totChainIn : ℕ := totBuf 0 + totPlans + totBuf (Fin.last L)
            let k_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (D_out s + cap_st s.castSucc i + K_out s i * w_chk s))
            let k_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (D_in s + cap_st s.succ j + K_in s j * w_chk s))
            let k_chk_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (D_out s + K_out s i))
            let k_chk_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (D_in s + K_in s j))
            let k_rr_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (R_out s + 2 * cap_st s.castSucc i))
            let k_rr_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (R_in s + 2 * cap_st s.succ j))
            let stageInW (s : Fin L) : ℕ :=
              totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ
            ∃ N_chain : TensorNet K totChainIn,
              (∀ v : Fin N_chain.numVerts, N_chain.deg v ≤ 3) ∧
              (∀ x : Fin totChainIn → Bool,
                let hBufOff : ∀ (s : Fin (L + 1)) (i : Fin (S_st s)),
                    bufOff s i + 2 * cap_st s i ≤ totBuf s := fun s i => by
                  have hsplit : totBuf s =
                      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i') +
                      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => ¬ (i'.1 < i.1)), 2 * cap_st s i') := by
                    dsimp only [totBuf]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hge : 2 * cap_st s i ≤
                      ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => ¬ (i'.1 < i.1)), 2 * cap_st s i' :=
                    Finset.single_le_sum (f := fun i' : Fin (S_st s) => 2 * cap_st s i')
                      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl _⟩)
                  dsimp only [bufOff]; omega
                let hPlanOff : ∀ s : Fin L, planOff s + stagePlanW s ≤ totPlans := fun s => by
                  have hsplit : totPlans =
                      (∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s') +
                      (∑ s' ∈ Finset.univ.filter (fun s' : Fin L => ¬ (s'.1 < s.1)), stagePlanW s') := by
                    dsimp only [totPlans]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hge : stagePlanW s ≤
                      ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => ¬ (s'.1 < s.1)), stagePlanW s' :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, Nat.lt_irrefl _⟩)
                  dsimp only [planOff]; omega
                let actBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
                  x ⟨bufOff 0 i + pos.1 * 2, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
                let valBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
                  x ⟨bufOff 0 i + pos.1 * 2 + 1, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
                let srcRunLen (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let srcRunDstOff (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + B_pos s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let edgeIdOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_e s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let lenOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let edgeIdIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_e s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let lenIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let dstRunLen (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let dstRunOutOff (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + B_pos s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let actBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
                  x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2, by
                    have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
                let valBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
                  x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2 + 1, by
                    have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
                let prefSrc (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_out s) => r'.1 < r.1), srcRunLen s i r'
                let totSrc (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
                  ∑ r : Fin (R_out s), srcRunLen s i r
                let prefOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_out s) => d'.1 < d.1), lenOut s i d'
                let totLenOut (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
                  ∑ d : Fin (D_out s), lenOut s i d
                let prefIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_in s) => d'.1 < d.1), lenIn s j d'
                let totLenIn (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
                  ∑ d : Fin (D_in s), lenIn s j d
                let prefDst (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_in s) => r'.1 < r.1), dstRunLen s j r'
                let totDst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
                  ∑ r : Fin (R_in s), dstRunLen s j r
                let validStage (s : Fin L) : Prop :=
                  (∀ i₁ d₁ i₂ d₂, 0 < lenOut s i₁ d₁ → 0 < lenOut s i₂ d₂ →
                    edgeIdOut s i₁ d₁ = edgeIdOut s i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
                  (∀ j₁ d₁ j₂ d₂, 0 < lenIn s j₁ d₁ → 0 < lenIn s j₂ d₂ →
                    edgeIdIn s j₁ d₁ = edgeIdIn s j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                  (∀ i : Fin (S_st s.castSucc),
                    totSrc s i = totLenOut s i ∧ totLenOut s i ≤ cap_st s.castSucc i ∧
                    (∀ (r : Fin (R_out s)) (q : ℕ), q < srcRunLen s i r →
                      srcRunDstOff s i r + q < totLenOut s i) ∧
                    (∀ (r₁ r₂ : Fin (R_out s)) (q₁ q₂ : ℕ),
                      q₁ < srcRunLen s i r₁ → q₂ < srcRunLen s i r₂ →
                      srcRunDstOff s i r₁ + q₁ = srcRunDstOff s i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
                  (∀ i d, 0 < lenOut s i d →
                    ∃ j d', 0 < lenIn s j d' ∧
                      edgeIdIn s j d' = edgeIdOut s i d ∧ lenIn s j d' = lenOut s i d) ∧
                  (∀ j d', 0 < lenIn s j d' →
                    ∃ i d, 0 < lenOut s i d ∧
                      edgeIdOut s i d = edgeIdIn s j d' ∧ lenOut s i d = lenIn s j d') ∧
                  (∀ j : Fin (S_st s.succ),
                    totDst s j = totLenIn s j ∧ totLenIn s j ≤ cap_st s.succ j ∧
                    (∀ (r : Fin (R_in s)) (q : ℕ), q < dstRunLen s j r →
                      dstRunOutOff s j r + q < totLenIn s j) ∧
                    (∀ (r₁ r₂ : Fin (R_in s)) (q₁ q₂ : ℕ),
                      q₁ < dstRunLen s j r₁ → q₂ < dstRunLen s j r₂ →
                      dstRunOutOff s j r₁ + q₁ = dstRunOutOff s j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
                let valMatchesStage (s : Fin L)
                    (vSrc : ∀ i : Fin (S_st s.castSucc), Fin (cap_st s.castSucc i) → Bool)
                    (vDst : ∀ j : Fin (S_st s.succ), Fin (cap_st s.succ j) → Bool) : Prop :=
                  (∀ (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j)),
                    ¬ (pos.1 < totDst s j) → vDst j pos = false) ∧
                  (∀ (i : Fin (S_st s.castSucc)) (r_s : Fin (R_out s)) (q_s : ℕ),
                    q_s < srcRunLen s i r_s →
                    ∀ (d : Fin (D_out s)), prefOut s i d ≤ srcRunDstOff s i r_s + q_s →
                      srcRunDstOff s i r_s + q_s < prefOut s i d + lenOut s i d →
                    ∀ (j : Fin (S_st s.succ)) (d' : Fin (D_in s)),
                      0 < lenIn s j d' → edgeIdIn s j d' = edgeIdOut s i d →
                    ∀ (r_d : Fin (R_in s)) (q_d : ℕ), q_d < dstRunLen s j r_d →
                      prefDst s j r_d + q_d =
                        prefIn s j d' + (srcRunDstOff s i r_s + q_s - prefOut s i d) →
                    ∃ (h1 : dstRunOutOff s j r_d + q_d < cap_st s.succ j)
                      (h2 : prefSrc s i r_s + q_s < cap_st s.castSucc i),
                      vDst j ⟨dstRunOutOff s j r_d + q_d, h1⟩ =
                        vSrc i ⟨prefSrc s i r_s + q_s, h2⟩)
                (∀ s : Fin L, validStage s) →
                (∀ (s : Fin L) (hs : s.1 + 1 < L) (j : Fin (S_st s.succ)),
                  totDst s j =
                    totSrc ⟨s.1 + 1, hs⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) j)) →
                (∀ v0 : ∀ i : Fin (S_st 0), Fin (cap_st 0 i) → Bool,
                  ∃! chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
                    chainBuf 0 = v0 ∧
                    ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ)) ∧
                N_chain.eval x =
                  if (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
                        actBuf0 i pos =
                          decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
                     (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
                        actBufL j pos =
                          decide (pos.1 < totDst ⟨L - 1, by omega⟩
                            (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
                     (∃ chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
                        chainBuf 0 = valBuf0 ∧ chainBuf (Fin.last L) = valBufL ∧
                        ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ))
                  then 1 else 0) ∧
              (N_chain.size : ℝ) ≤
                (cEs : ℝ) *
                  ∑ s : Fin L,
                    ((((∑ i : Fin (S_st s.castSucc),
                          (2 ^ k_src s i * (k_src s i + 1) ^ 2 *
                              (B_s_out s + B_pos s + k_src s i + 2) +
                           2 ^ k_chk_out s i * (k_chk_out s i + 1) ^ 2 *
                              (B_e s + B_pos s + k_chk_out s i + 2) +
                           (D_out s + K_out s i + 1) * (B_pos s + 1) ^ 2 +
                           2 ^ k_rr_src s i * (k_rr_src s i + 1) ^ 2 *
                              (B_pos s + k_rr_src s i + 2)) +
                        ∑ j : Fin (S_st s.succ),
                          (2 ^ k_dst s j * (k_dst s j + 1) ^ 2 *
                              (B_s_in s + B_pos s + k_dst s j + 2) +
                           2 ^ k_chk_in s j * (k_chk_in s j + 1) ^ 2 *
                              (B_e s + B_pos s + k_chk_in s j + 2) +
                           (D_in s + K_in s j + 1) * (B_pos s + 1) ^ 2 +
                           2 ^ k_rr_dst s j * (k_rr_dst s j + 1) ^ 2 *
                              (B_pos s + k_rr_dst s j + 2)) +
                        stageInW s + 1 : ℕ) : ℝ) +
                       C_rt * (M_st s : ℝ) *
                         ((B_e s + 2 * B_pos s + w_chk s + 1 : ℕ) : ℝ) * (h_st s : ℝ) ^ ζ))) := by
  intro K _ a C_rt ζ ha hCrt hζ hBij L hL S_st cap_st R_out R_in D_out D_in w_chk
    B_s_out B_s_in B_e B_pos hw hBsOut hBsIn hBpSrc hBpDst
    K_out K_in N_src_chk N_dst_chk M_st h_st hWide
    totBuf bufOff srcPlanW dstPlanW totPlanSrc totPlanDst stagePlanW planOff
    totPlans totChainIn k_src k_dst k_chk_out k_chk_in k_rr_src k_rr_dst stageInW
  obtain ⟨N_chain, hT, hE, hS⟩ := extForwardChain_exists (K := K) a C_rt ζ ha hCrt hζ hBij
    L hL S_st cap_st R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos
    hw hBsOut hBsIn hBpSrc hBpDst hWide
  refine ⟨N_chain, hT, fun x hValidAll hConsist => ⟨?_, hE x hValidAll hConsist⟩, hS⟩
  intro v0
  exact extForwardChain_unique L S_st cap_st _
    (fun s vSrc => extForwardStage_unique (S_st s.castSucc) (S_st s.succ)
      (cap_st s.castSucc) (cap_st s.succ) (R_out s) (R_in s) (D_out s) (D_in s)
      _ _ _ _ _ _ _ _ (hValidAll s).1 (hValidAll s).2.1 (hValidAll s).2.2.1
      (hValidAll s).2.2.2.1 (hValidAll s).2.2.2.2.1 (hValidAll s).2.2.2.2.2 vSrc)
    v0

end SimpleOmega94.Step2SharpExt

open SimpleOmega94

theorem solution :
    ∃ C_es : ℕ, 1 ≤ C_es ∧
      -- =======================================================================
      -- PART 2: Single-stage dyadic external-bit forwarding (`extForwardStageNet`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
        (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
          (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ),
          1 ≤ w_chk →
          D_out ≤ 2 ^ B_s_out → D_in ≤ 2 ^ B_s_in →
          (∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos) →
          (∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos) →
          let K_out (i : Fin S_src) : ℕ := (cap_src i + w_chk - 1) / w_chk + D_out
          let K_in (j : Fin S_dst) : ℕ := (cap_dst j + w_chk - 1) / w_chk + D_in
          let N_src_chk : ℕ := ∑ i : Fin S_src, K_out i
          let N_dst_chk : ℕ := ∑ j : Fin S_dst, K_in j
          let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
          let h_st : ℕ := max 1 (Nat.clog 2 M_st)
          h_st ^ a ≤ B_e + 2 * B_pos + w_chk + 1 →
          let bufSrcOff (i : Fin S_src) : ℕ :=
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i'
          let totBufSrc : ℕ := ∑ i : Fin S_src, 2 * cap_src i
          let srcPlanW : ℕ := R_out * (2 * B_pos) + D_out * (B_e + B_pos)
          let totPlanSrc : ℕ := S_src * srcPlanW
          let dstPlanW : ℕ := D_in * (B_e + B_pos) + R_in * (2 * B_pos)
          let totPlanDst : ℕ := S_dst * dstPlanW
          let bufDstOff (j : Fin S_dst) : ℕ :=
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j'
          let totBufDst : ℕ := ∑ j : Fin S_dst, 2 * cap_dst j
          let totIn : ℕ := totBufSrc + totPlanSrc + totPlanDst + totBufDst
          let k_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
          let k_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
          let k_chk_out (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + K_out i))
          let k_chk_in (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + K_in j))
          let k_rr_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (R_out + 2 * cap_src i))
          let k_rr_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (R_in + 2 * cap_dst j))
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let hBufSrcOff : ∀ i : Fin S_src, bufSrcOff i + 2 * cap_src i ≤ totBufSrc := fun i => by
                have hsplit : totBufSrc =
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), 2 * cap_src i') +
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), 2 * cap_src i') := by
                  dsimp only [totBufSrc]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : 2 * cap_src i ≤
                    ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), 2 * cap_src i' :=
                  Finset.single_le_sum (f := fun i' : Fin S_src => 2 * cap_src i')
                    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl _⟩)
                dsimp only [bufSrcOff]; omega
              let hBufDstOff : ∀ j : Fin S_dst, bufDstOff j + 2 * cap_dst j ≤ totBufDst := fun j => by
                have hsplit : totBufDst =
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), 2 * cap_dst j') +
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), 2 * cap_dst j') := by
                  dsimp only [totBufDst]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : 2 * cap_dst j ≤
                    ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), 2 * cap_dst j' :=
                  Finset.single_le_sum (f := fun j' : Fin S_dst => 2 * cap_dst j')
                    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_irrefl _⟩)
                dsimp only [bufDstOff]; omega
              let actBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨bufSrcOff i + pos.1 * 2, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
              let valBufSrc (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨bufSrcOff i + pos.1 * 2 + 1, by have := hBufSrcOff i; dsimp only [totIn]; omega⟩
              let srcRunLen (i : Fin S_src) (r : Fin R_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let srcRunDstOff (i : Fin S_src) (r : Fin R_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + r.1 * (2 * B_pos) + B_pos + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_out * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + i.1 * srcPlanW + R_out * (2 * B_pos) + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have h1 : (i.1 + 1) * srcPlanW ≤ S_src * srcPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanSrc, srcPlanW] at h1 h2 ⊢; omega⟩
              let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let dstRunLen (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let dstRunOutOff (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totBufSrc + totPlanSrc + j.1 * dstPlanW + D_in * (B_e + B_pos) + r.1 * (2 * B_pos) + B_pos + b.1, by
                    have h1 : (j.1 + 1) * dstPlanW ≤ S_dst * dstPlanW := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    have h2 : (r.1 + 1) * (2 * B_pos) ≤ R_in * (2 * B_pos) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h2
                    dsimp only [totIn, totPlanDst, dstPlanW] at h1 h2 ⊢; omega⟩
              let actBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2, by
                  have := hBufDstOff j; dsimp only [totIn]; omega⟩
              let valBufDst (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totBufSrc + totPlanSrc + totPlanDst + bufDstOff j + pos.1 * 2 + 1, by
                  have := hBufDstOff j; dsimp only [totIn]; omega⟩
              let prefSrc (i : Fin S_src) (r : Fin R_out) : ℕ :=
                ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), srcRunLen i r'
              let totSrc (i : Fin S_src) : ℕ := ∑ r : Fin R_out, srcRunLen i r
              let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
              let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
              let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
              let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
              let prefDst (j : Fin S_dst) (r : Fin R_in) : ℕ :=
                ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), dstRunLen j r'
              let totDst (j : Fin S_dst) : ℕ := ∑ r : Fin R_in, dstRunLen j r
              let validPlan : Prop :=
                (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
                  edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
                (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
                  edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                (∀ i : Fin S_src,
                  totSrc i = totLenOut i ∧ totLenOut i ≤ cap_src i ∧
                  (∀ (r : Fin R_out) (q : ℕ), q < srcRunLen i r → srcRunDstOff i r + q < totLenOut i) ∧
                  (∀ (r₁ r₂ : Fin R_out) (q₁ q₂ : ℕ), q₁ < srcRunLen i r₁ → q₂ < srcRunLen i r₂ →
                    srcRunDstOff i r₁ + q₁ = srcRunDstOff i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
                (∀ i d, 0 < lenOut i d →
                  ∃ j d', 0 < lenIn j d' ∧ edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d) ∧
                (∀ j d', 0 < lenIn j d' →
                  ∃ i d, 0 < lenOut i d ∧ edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d') ∧
                (∀ j : Fin S_dst,
                  totDst j = totLenIn j ∧ totLenIn j ≤ cap_dst j ∧
                  (∀ (r : Fin R_in) (q : ℕ), q < dstRunLen j r → dstRunOutOff j r + q < totLenIn j) ∧
                  (∀ (r₁ r₂ : Fin R_in) (q₁ q₂ : ℕ), q₁ < dstRunLen j r₁ → q₂ < dstRunLen j r₂ →
                    dstRunOutOff j r₁ + q₁ = dstRunOutOff j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
              let valMatchesStage
                  (vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool)
                  (vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool) : Prop :=
                (∀ (j : Fin S_dst) (pos : Fin (cap_dst j)), ¬ (pos.1 < totDst j) → vDst j pos = false) ∧
                (∀ (i : Fin S_src) (r_s : Fin R_out) (q_s : ℕ), q_s < srcRunLen i r_s →
                  ∀ (d : Fin D_out), prefOut i d ≤ srcRunDstOff i r_s + q_s →
                    srcRunDstOff i r_s + q_s < prefOut i d + lenOut i d →
                  ∀ (j : Fin S_dst) (d' : Fin D_in), 0 < lenIn j d' → edgeIdIn j d' = edgeIdOut i d →
                  ∀ (r_d : Fin R_in) (q_d : ℕ), q_d < dstRunLen j r_d →
                    prefDst j r_d + q_d = prefIn j d' + (srcRunDstOff i r_s + q_s - prefOut i d) →
                  ∃ (h1 : dstRunOutOff j r_d + q_d < cap_dst j) (h2 : prefSrc i r_s + q_s < cap_src i),
                    vDst j ⟨dstRunOutOff j r_d + q_d, h1⟩ = vSrc i ⟨prefSrc i r_s + q_s, h2⟩)
              validPlan →
              (∀ vSrc : ∀ i : Fin S_src, Fin (cap_src i) → Bool,
                ∃! vDst : ∀ j : Fin S_dst, Fin (cap_dst j) → Bool,
                  valMatchesStage vSrc vDst) ∧
              N.eval x =
                if (∀ i pos, actBufSrc i pos = decide (pos.1 < totSrc i)) ∧
                   (∀ j pos, actBufDst j pos = decide (pos.1 < totDst j)) ∧
                   valMatchesStage valBufSrc valBufDst
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (C_es : ℝ) *
                (((∑ i : Fin S_src,
                    (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
                     2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
                     (D_out + K_out i + 1) * (B_pos + 1) ^ 2 +
                     2 ^ k_rr_src i * (k_rr_src i + 1) ^ 2 * (B_pos + k_rr_src i + 2)) +
                  ∑ j : Fin S_dst,
                    (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
                     2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
                     (D_in + K_in j + 1) * (B_pos + 1) ^ 2 +
                     2 ^ k_rr_dst j * (k_rr_dst j + 1) ^ 2 * (B_pos + k_rr_dst j + 2)) +
                  totIn + 1 : ℕ) : ℝ) +
                 C_rt * (M_st : ℝ) *
                   ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) ∧
      -- =======================================================================
      -- PART 3: Multi-stage external-bit forwarding chain (`extForwardChainNet`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
        (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (L : ℕ) (hL : 1 ≤ L),
          ∀ (S_st : Fin (L + 1) → ℕ)
            (cap_st : ∀ s : Fin (L + 1), Fin (S_st s) → ℕ)
            (R_out R_in D_out D_in w_chk B_s_out B_s_in B_e B_pos : Fin L → ℕ),
            (∀ s : Fin L, 1 ≤ w_chk s) →
            (∀ s : Fin L, D_out s ≤ 2 ^ B_s_out s) →
            (∀ s : Fin L, D_in s ≤ 2 ^ B_s_in s) →
            (∀ (s : Fin L) (i : Fin (S_st s.castSucc)),
              cap_st s.castSucc i + w_chk s + D_out s < 2 ^ B_pos s) →
            (∀ (s : Fin L) (j : Fin (S_st s.succ)),
              cap_st s.succ j + w_chk s + D_in s < 2 ^ B_pos s) →
            let K_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              (cap_st s.castSucc i + w_chk s - 1) / w_chk s + D_out s
            let K_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              (cap_st s.succ j + w_chk s - 1) / w_chk s + D_in s
            let N_src_chk (s : Fin L) : ℕ := ∑ i : Fin (S_st s.castSucc), K_out s i
            let N_dst_chk (s : Fin L) : ℕ := ∑ j : Fin (S_st s.succ), K_in s j
            let M_st (s : Fin L) : ℕ := max 1 (max (N_src_chk s) (N_dst_chk s))
            let h_st (s : Fin L) : ℕ := max 1 (Nat.clog 2 (M_st s))
            (∀ s : Fin L, (h_st s) ^ a ≤ B_e s + 2 * B_pos s + w_chk s + 1) →
            let totBuf (s : Fin (L + 1)) : ℕ := ∑ i : Fin (S_st s), 2 * cap_st s i
            let bufOff (s : Fin (L + 1)) (i : Fin (S_st s)) : ℕ :=
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i'
            let srcPlanW (s : Fin L) : ℕ := R_out s * (2 * B_pos s) + D_out s * (B_e s + B_pos s)
            let dstPlanW (s : Fin L) : ℕ := D_in s * (B_e s + B_pos s) + R_in s * (2 * B_pos s)
            let totPlanSrc (s : Fin L) : ℕ := S_st s.castSucc * srcPlanW s
            let totPlanDst (s : Fin L) : ℕ := S_st s.succ * dstPlanW s
            let stagePlanW (s : Fin L) : ℕ := totPlanSrc s + totPlanDst s
            let planOff (s : Fin L) : ℕ :=
              ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s'
            let totPlans : ℕ := ∑ s : Fin L, stagePlanW s
            let totChainIn : ℕ := totBuf 0 + totPlans + totBuf (Fin.last L)
            let k_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (D_out s + cap_st s.castSucc i + K_out s i * w_chk s))
            let k_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (D_in s + cap_st s.succ j + K_in s j * w_chk s))
            let k_chk_out (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (D_out s + K_out s i))
            let k_chk_in (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (D_in s + K_in s j))
            let k_rr_src (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
              max 1 (Nat.clog 2 (R_out s + 2 * cap_st s.castSucc i))
            let k_rr_dst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
              max 1 (Nat.clog 2 (R_in s + 2 * cap_st s.succ j))
            let stageInW (s : Fin L) : ℕ :=
              totBuf s.castSucc + totPlanSrc s + totPlanDst s + totBuf s.succ
            ∃ N_chain : TensorNet K totChainIn,
              (∀ v : Fin N_chain.numVerts, N_chain.deg v ≤ 3) ∧
              (∀ x : Fin totChainIn → Bool,
                let hBufOff : ∀ (s : Fin (L + 1)) (i : Fin (S_st s)),
                    bufOff s i + 2 * cap_st s i ≤ totBuf s := fun s i => by
                  have hsplit : totBuf s =
                      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => i'.1 < i.1), 2 * cap_st s i') +
                      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => ¬ (i'.1 < i.1)), 2 * cap_st s i') := by
                    dsimp only [totBuf]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hge : 2 * cap_st s i ≤
                      ∑ i' ∈ Finset.univ.filter (fun i' : Fin (S_st s) => ¬ (i'.1 < i.1)), 2 * cap_st s i' :=
                    Finset.single_le_sum (f := fun i' : Fin (S_st s) => 2 * cap_st s i')
                      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl _⟩)
                  dsimp only [bufOff]; omega
                let hPlanOff : ∀ s : Fin L, planOff s + stagePlanW s ≤ totPlans := fun s => by
                  have hsplit : totPlans =
                      (∑ s' ∈ Finset.univ.filter (fun s' : Fin L => s'.1 < s.1), stagePlanW s') +
                      (∑ s' ∈ Finset.univ.filter (fun s' : Fin L => ¬ (s'.1 < s.1)), stagePlanW s') := by
                    dsimp only [totPlans]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hge : stagePlanW s ≤
                      ∑ s' ∈ Finset.univ.filter (fun s' : Fin L => ¬ (s'.1 < s.1)), stagePlanW s' :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, Nat.lt_irrefl _⟩)
                  dsimp only [planOff]; omega
                let actBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
                  x ⟨bufOff 0 i + pos.1 * 2, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
                let valBuf0 (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)) : Bool :=
                  x ⟨bufOff 0 i + pos.1 * 2 + 1, by have := hBufOff 0 i; dsimp only [totChainIn]; omega⟩
                let srcRunLen (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let srcRunDstOff (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + r.1 * (2 * B_pos s) + B_pos s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_out s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let edgeIdOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_e s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let lenOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + i.1 * srcPlanW s + R_out s * (2 * B_pos s) + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (i.1 + 1) * srcPlanW s ≤ S_st s.castSucc * srcPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_out s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanSrc, srcPlanW] at hp h1 h2 ⊢; omega⟩
                let edgeIdIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_e s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let lenIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + d.1 * (B_e s + B_pos s) + B_e s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (d.1 + 1) * (B_e s + B_pos s) ≤ D_in s * (B_e s + B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let dstRunLen (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let dstRunOutOff (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  bitsToNat fun b : Fin (B_pos s) =>
                    x ⟨totBuf 0 + planOff s + totPlanSrc s + j.1 * dstPlanW s + D_in s * (B_e s + B_pos s) + r.1 * (2 * B_pos s) + B_pos s + b.1, by
                      have hp := hPlanOff s
                      have h1 : (j.1 + 1) * dstPlanW s ≤ S_st s.succ * dstPlanW s := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h1
                      have h2 : (r.1 + 1) * (2 * B_pos s) ≤ R_in s * (2 * B_pos s) := Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at h2
                      dsimp only [totChainIn, stagePlanW, totPlanDst, dstPlanW] at hp h1 h2 ⊢; omega⟩
                let actBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
                  x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2, by
                    have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
                let valBufL (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)) : Bool :=
                  x ⟨totBuf 0 + totPlans + bufOff (Fin.last L) j + pos.1 * 2 + 1, by
                    have := hBufOff (Fin.last L) j; dsimp only [totChainIn]; omega⟩
                let prefSrc (s : Fin L) (i : Fin (S_st s.castSucc)) (r : Fin (R_out s)) : ℕ :=
                  ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_out s) => r'.1 < r.1), srcRunLen s i r'
                let totSrc (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
                  ∑ r : Fin (R_out s), srcRunLen s i r
                let prefOut (s : Fin L) (i : Fin (S_st s.castSucc)) (d : Fin (D_out s)) : ℕ :=
                  ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_out s) => d'.1 < d.1), lenOut s i d'
                let totLenOut (s : Fin L) (i : Fin (S_st s.castSucc)) : ℕ :=
                  ∑ d : Fin (D_out s), lenOut s i d
                let prefIn (s : Fin L) (j : Fin (S_st s.succ)) (d : Fin (D_in s)) : ℕ :=
                  ∑ d' ∈ Finset.univ.filter (fun d' : Fin (D_in s) => d'.1 < d.1), lenIn s j d'
                let totLenIn (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
                  ∑ d : Fin (D_in s), lenIn s j d
                let prefDst (s : Fin L) (j : Fin (S_st s.succ)) (r : Fin (R_in s)) : ℕ :=
                  ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R_in s) => r'.1 < r.1), dstRunLen s j r'
                let totDst (s : Fin L) (j : Fin (S_st s.succ)) : ℕ :=
                  ∑ r : Fin (R_in s), dstRunLen s j r
                let validStage (s : Fin L) : Prop :=
                  (∀ i₁ d₁ i₂ d₂, 0 < lenOut s i₁ d₁ → 0 < lenOut s i₂ d₂ →
                    edgeIdOut s i₁ d₁ = edgeIdOut s i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) ∧
                  (∀ j₁ d₁ j₂ d₂, 0 < lenIn s j₁ d₁ → 0 < lenIn s j₂ d₂ →
                    edgeIdIn s j₁ d₁ = edgeIdIn s j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                  (∀ i : Fin (S_st s.castSucc),
                    totSrc s i = totLenOut s i ∧ totLenOut s i ≤ cap_st s.castSucc i ∧
                    (∀ (r : Fin (R_out s)) (q : ℕ), q < srcRunLen s i r →
                      srcRunDstOff s i r + q < totLenOut s i) ∧
                    (∀ (r₁ r₂ : Fin (R_out s)) (q₁ q₂ : ℕ),
                      q₁ < srcRunLen s i r₁ → q₂ < srcRunLen s i r₂ →
                      srcRunDstOff s i r₁ + q₁ = srcRunDstOff s i r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂)) ∧
                  (∀ i d, 0 < lenOut s i d →
                    ∃ j d', 0 < lenIn s j d' ∧
                      edgeIdIn s j d' = edgeIdOut s i d ∧ lenIn s j d' = lenOut s i d) ∧
                  (∀ j d', 0 < lenIn s j d' →
                    ∃ i d, 0 < lenOut s i d ∧
                      edgeIdOut s i d = edgeIdIn s j d' ∧ lenOut s i d = lenIn s j d') ∧
                  (∀ j : Fin (S_st s.succ),
                    totDst s j = totLenIn s j ∧ totLenIn s j ≤ cap_st s.succ j ∧
                    (∀ (r : Fin (R_in s)) (q : ℕ), q < dstRunLen s j r →
                      dstRunOutOff s j r + q < totLenIn s j) ∧
                    (∀ (r₁ r₂ : Fin (R_in s)) (q₁ q₂ : ℕ),
                      q₁ < dstRunLen s j r₁ → q₂ < dstRunLen s j r₂ →
                      dstRunOutOff s j r₁ + q₁ = dstRunOutOff s j r₂ + q₂ → r₁ = r₂ ∧ q₁ = q₂))
                let valMatchesStage (s : Fin L)
                    (vSrc : ∀ i : Fin (S_st s.castSucc), Fin (cap_st s.castSucc i) → Bool)
                    (vDst : ∀ j : Fin (S_st s.succ), Fin (cap_st s.succ j) → Bool) : Prop :=
                  (∀ (j : Fin (S_st s.succ)) (pos : Fin (cap_st s.succ j)),
                    ¬ (pos.1 < totDst s j) → vDst j pos = false) ∧
                  (∀ (i : Fin (S_st s.castSucc)) (r_s : Fin (R_out s)) (q_s : ℕ),
                    q_s < srcRunLen s i r_s →
                    ∀ (d : Fin (D_out s)), prefOut s i d ≤ srcRunDstOff s i r_s + q_s →
                      srcRunDstOff s i r_s + q_s < prefOut s i d + lenOut s i d →
                    ∀ (j : Fin (S_st s.succ)) (d' : Fin (D_in s)),
                      0 < lenIn s j d' → edgeIdIn s j d' = edgeIdOut s i d →
                    ∀ (r_d : Fin (R_in s)) (q_d : ℕ), q_d < dstRunLen s j r_d →
                      prefDst s j r_d + q_d =
                        prefIn s j d' + (srcRunDstOff s i r_s + q_s - prefOut s i d) →
                    ∃ (h1 : dstRunOutOff s j r_d + q_d < cap_st s.succ j)
                      (h2 : prefSrc s i r_s + q_s < cap_st s.castSucc i),
                      vDst j ⟨dstRunOutOff s j r_d + q_d, h1⟩ =
                        vSrc i ⟨prefSrc s i r_s + q_s, h2⟩)
                (∀ s : Fin L, validStage s) →
                (∀ (s : Fin L) (hs : s.1 + 1 < L) (j : Fin (S_st s.succ)),
                  totDst s j =
                    totSrc ⟨s.1 + 1, hs⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) j)) →
                (∀ v0 : ∀ i : Fin (S_st 0), Fin (cap_st 0 i) → Bool,
                  ∃! chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
                    chainBuf 0 = v0 ∧
                    ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ)) ∧
                N_chain.eval x =
                  if (∀ (i : Fin (S_st 0)) (pos : Fin (cap_st 0 i)),
                        actBuf0 i pos =
                          decide (pos.1 < totSrc ⟨0, by omega⟩ (Fin.cast (congrArg S_st (Fin.ext rfl)) i))) ∧
                     (∀ (j : Fin (S_st (Fin.last L))) (pos : Fin (cap_st (Fin.last L) j)),
                        actBufL j pos =
                          decide (pos.1 < totDst ⟨L - 1, by omega⟩
                            (Fin.cast (congrArg S_st (Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega))) j))) ∧
                     (∃ chainBuf : ∀ s : Fin (L + 1), ∀ i : Fin (S_st s), Fin (cap_st s i) → Bool,
                        chainBuf 0 = valBuf0 ∧ chainBuf (Fin.last L) = valBufL ∧
                        ∀ s : Fin L, valMatchesStage s (chainBuf s.castSucc) (chainBuf s.succ))
                  then 1 else 0) ∧
              (N_chain.size : ℝ) ≤
                (C_es : ℝ) *
                  ∑ s : Fin L,
                    ((((∑ i : Fin (S_st s.castSucc),
                          (2 ^ k_src s i * (k_src s i + 1) ^ 2 *
                              (B_s_out s + B_pos s + k_src s i + 2) +
                           2 ^ k_chk_out s i * (k_chk_out s i + 1) ^ 2 *
                              (B_e s + B_pos s + k_chk_out s i + 2) +
                           (D_out s + K_out s i + 1) * (B_pos s + 1) ^ 2 +
                           2 ^ k_rr_src s i * (k_rr_src s i + 1) ^ 2 *
                              (B_pos s + k_rr_src s i + 2)) +
                        ∑ j : Fin (S_st s.succ),
                          (2 ^ k_dst s j * (k_dst s j + 1) ^ 2 *
                              (B_s_in s + B_pos s + k_dst s j + 2) +
                           2 ^ k_chk_in s j * (k_chk_in s j + 1) ^ 2 *
                              (B_e s + B_pos s + k_chk_in s j + 2) +
                           (D_in s + K_in s j + 1) * (B_pos s + 1) ^ 2 +
                           2 ^ k_rr_dst s j * (k_rr_dst s j + 1) ^ 2 *
                              (B_pos s + k_rr_dst s j + 2)) +
                        stageInW s + 1 : ℕ) : ℝ) +
                       C_rt * (M_st s : ℝ) *
                         ((B_e s + 2 * B_pos s + w_chk s + 1 : ℕ) : ℝ) * (h_st s : ℝ) ^ ζ))) := by
  exact ⟨Step2SharpExt.cEs, by dsimp only [Step2SharpExt.cEs, Step2SharpExt.cSt]; omega,
    Step2SharpExt.part1_sharp_ext, Step2SharpExt.part2_sharp_ext⟩
