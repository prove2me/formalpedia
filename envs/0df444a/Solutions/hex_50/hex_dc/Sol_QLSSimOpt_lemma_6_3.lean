-- Prove2me | solution 1 for QLSSimOpt.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:57:11.61383+00:00
-- url     : https://prove2.me/submissions/e9dcafc4-8797-49b4-9d34-9e86c61445d3

import Mathlib
import Definitions.hex_33.hex_15.Def_QLSSimOpt_History

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

open QLSSimOpt

namespace L63

variable {m : ℕ}

/-- Accumulated flips `w_t = f_0 ⊕ ⋯ ⊕ f_{t-1}`. -/
def wacc (ℓ : ℕ) (z : Fin m → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => xor (wacc ℓ z t) (histFlip ℓ m z t)

lemma flip_early (ℓ : ℕ) (z : Fin m → Bool) (t : ℕ) (ht : t + 1 < ℓ) : histFlip ℓ m z t = false := by
  unfold histFlip
  rw [dif_neg (by omega), dif_neg (by omega)]

lemma flip_mid (ℓ : ℕ) (z : Fin m → Bool) (t : ℕ) (h1 : ℓ - 1 + m ≤ t) (h2 : t < 2 * ℓ - 1 + m)
    (hℓ : 1 ≤ ℓ) : histFlip ℓ m z t = false := by
  unfold histFlip
  rw [dif_neg (by omega), dif_neg (by omega)]

lemma flip_late (ℓ : ℕ) (z : Fin m → Bool) (t : ℕ) (h1 : 2 * ℓ - 1 + 2 * m ≤ t) (hℓ : 1 ≤ ℓ) :
    histFlip ℓ m z t = false := by
  unfold histFlip
  rw [dif_neg (by omega), dif_neg (by omega)]

lemma wacc_early (ℓ : ℕ) (z : Fin m → Bool) (t : ℕ) (ht : t < ℓ) : wacc ℓ z t = false := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [wacc, ih (by omega), flip_early ℓ z t ht, Bool.xor_false]

/-- Parity of the first `i` bits. -/
def ppar (z : Fin m → Bool) (i : ℕ) : Bool :=
  decide ((Finset.univ.filter fun k : Fin m => (k : ℕ) < i ∧ z k = true).card % 2 = 1)

/-- Parity of the last `i` bits. -/
def spar (z : Fin m → Bool) (i : ℕ) : Bool :=
  decide ((Finset.univ.filter fun k : Fin m => m - i ≤ (k : ℕ) ∧ z k = true).card % 2 = 1)

lemma card_step (s : Finset (Fin m)) (k : Fin m) (hk : k ∉ s) (b : Bool) :
    decide (((if b = true then insert k s else s).card) % 2 = 1) = xor (decide (s.card % 2 = 1)) b := by
  cases b
  · simp
  · simp only [if_true, Finset.card_insert_of_notMem hk, Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one s.card with h | h <;> simp [h, Nat.add_mod]

lemma wacc_first (ℓ : ℕ) (z : Fin m → Bool) (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : i ≤ m) :
    wacc ℓ z (ℓ - 1 + i) = ppar z i := by
  induction i with
  | zero =>
    rw [Nat.add_zero, wacc_early ℓ z _ (by omega)]
    simp [ppar]
  | succ i ih =>
    rw [show ℓ - 1 + (i + 1) = (ℓ - 1 + i) + 1 by omega, wacc, ih (by omega)]
    have hf : histFlip ℓ m z (ℓ - 1 + i) = z ⟨i, by omega⟩ := by
      unfold histFlip
      rw [dif_pos (by omega)]
      congr 1; ext; simp
    rw [hf]
    unfold ppar
    have : (Finset.univ.filter fun k : Fin m => (k : ℕ) < i + 1 ∧ z k = true) =
        if z ⟨i, by omega⟩ = true then insert ⟨i, by omega⟩
          (Finset.univ.filter fun k : Fin m => (k : ℕ) < i ∧ z k = true)
        else (Finset.univ.filter fun k : Fin m => (k : ℕ) < i ∧ z k = true) := by
      ext k
      split_ifs with hz
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
          · exact Or.inr ⟨h, h2⟩
          · exact Or.inl (Fin.ext h)
        · rintro (h | ⟨h1, h2⟩)
          · subst h; exact ⟨by simp, hz⟩
          · exact ⟨by omega, h2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
          · exact ⟨h, h2⟩
          · exfalso; apply hz; rw [← h2]; congr 1; exact (Fin.ext h).symm
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this, card_step]
    simp

lemma wacc_mid (ℓ : ℕ) (z : Fin m → Bool) (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : i ≤ ℓ) :
    wacc ℓ z (ℓ - 1 + m + i) = ppar z m := by
  induction i with
  | zero => rw [Nat.add_zero]; exact wacc_first ℓ z hℓ m le_rfl
  | succ i ih =>
    rw [show ℓ - 1 + m + (i + 1) = (ℓ - 1 + m + i) + 1 by omega, wacc, ih (by omega),
      flip_mid ℓ z _ (by omega) (by omega) hℓ, Bool.xor_false]

lemma wacc_second (ℓ : ℕ) (z : Fin m → Bool) (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : i ≤ m) :
    wacc ℓ z (2 * ℓ - 1 + m + i) = xor (ppar z m) (spar z i) := by
  induction i with
  | zero =>
    rw [Nat.add_zero, show 2 * ℓ - 1 + m = ℓ - 1 + m + ℓ by omega, wacc_mid ℓ z hℓ ℓ le_rfl]
    have : spar z 0 = false := by
      unfold spar
      simp only [Nat.sub_zero, decide_eq_false_iff_not]
      have : (Finset.univ.filter fun k : Fin m => m ≤ (k : ℕ) ∧ z k = true) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; have := k.isLt; omega
      rw [this]; simp
    rw [this, Bool.xor_false]
  | succ i ih =>
    rw [show 2 * ℓ - 1 + m + (i + 1) = (2 * ℓ - 1 + m + i) + 1 by omega, wacc, ih (by omega)]
    have hf : histFlip ℓ m z (2 * ℓ - 1 + m + i) = z ⟨m - 1 - i, by omega⟩ := by
      unfold histFlip
      rw [dif_neg (by omega), dif_pos (by omega)]
      congr 1; ext; simp
    rw [hf, Bool.xor_assoc]
    congr 1
    unfold spar
    have : (Finset.univ.filter fun k : Fin m => m - (i + 1) ≤ (k : ℕ) ∧ z k = true) =
        if z ⟨m - 1 - i, by omega⟩ = true then insert ⟨m - 1 - i, by omega⟩
          (Finset.univ.filter fun k : Fin m => m - i ≤ (k : ℕ) ∧ z k = true)
        else (Finset.univ.filter fun k : Fin m => m - i ≤ (k : ℕ) ∧ z k = true) := by
      ext k
      split_ifs with hz
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hk : (k : ℕ) = m - 1 - i
          · exact Or.inl (Fin.ext hk)
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · subst h; exact ⟨by simp; omega, hz⟩
          · exact ⟨by omega, h2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hk : (k : ℕ) = m - 1 - i
          · exfalso; apply hz; rw [← h2]; congr 1; exact (Fin.ext hk).symm
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this, card_step _ _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]; intro h; omega)]

lemma ppar_full (z : Fin m → Bool) : ppar z m = parity z := by
  unfold ppar parity
  have : (Finset.univ.filter fun k : Fin m => (k : ℕ) < m ∧ z k = true) =
      Finset.univ.filter fun k : Fin m => z k = true := by
    ext k; simp [k.isLt]
  rw [this]

lemma spar_full (z : Fin m → Bool) : spar z m = parity z := by
  unfold spar parity
  have : (Finset.univ.filter fun k : Fin m => m - m ≤ (k : ℕ) ∧ z k = true) =
      Finset.univ.filter fun k : Fin m => z k = true := by
    ext k; simp
  rw [this]

lemma wacc_L (ℓ : ℕ) (z : Fin m → Bool) (hℓ : 1 ≤ ℓ) : wacc ℓ z (2 * ℓ + 2 * m) = false := by
  have h1 := wacc_second ℓ z hℓ m le_rfl
  rw [ppar_full, spar_full, Bool.xor_self] at h1
  rw [show 2 * ℓ + 2 * m = (2 * ℓ - 1 + m + m) + 1 by omega, wacc, h1,
    flip_late ℓ z _ (by omega) hℓ, Bool.xor_false]

lemma wacc_T (ℓ : ℕ) (z : Fin m → Bool) (hℓ : 1 ≤ ℓ) (t : ℕ) (h1 : ℓ + m - 1 ≤ t)
    (h2 : t ≤ 2 * ℓ + m - 2) : wacc ℓ z t = parity z := by
  rw [show t = ℓ - 1 + m + (t - (ℓ - 1 + m)) by omega, wacc_mid ℓ z hℓ _ (by omega), ppar_full]

lemma wacc_step (ℓ : ℕ) (z : Fin m → Bool) (hℓ : 1 ≤ ℓ) (t : ℕ) (ht : t < 2 * ℓ + 2 * m) :
    wacc ℓ z ((t + 1) % (2 * ℓ + 2 * m)) = xor (wacc ℓ z t) (histFlip ℓ m z t) := by
  by_cases h : t + 1 < 2 * ℓ + 2 * m
  · rw [Nat.mod_eq_of_lt h]; rfl
  · have : t + 1 = 2 * ℓ + 2 * m := by omega
    rw [this, Nat.mod_self]
    have h2 : wacc ℓ z (t + 1) = xor (wacc ℓ z t) (histFlip ℓ m z t) := rfl
    rw [← h2, this, wacc_L ℓ z hℓ]; rfl

lemma predMod (N t : ℕ) (ht : t < N) : (t + N - 1) % N = if t = 0 then N - 1 else t - 1 := by
  split_ifs with h
  · subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show t + N - 1 = (t - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma succMod (N s : ℕ) (hs : s < N) : (s + 1) % N = if s + 1 = N then 0 else s + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma modA (N t : ℕ) (ht : t < N) : ((t + N - 1) % N + 1) % N = t := by
  rw [predMod N t ht]
  split_ifs with h
  · rw [show N - 1 + 1 = N by omega, Nat.mod_self, h]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma modB (N s t : ℕ) (hs : s < N) (ht : t < N) (h : t = (s + 1) % N) : s = (t + N - 1) % N := by
  rw [succMod N s hs] at h
  rw [predMod N t ht]
  split_ifs at h ⊢ with h1 h2 h2 <;> omega

lemma spec_eq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    specNorm M = ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M)‖ := by
  unfold specNorm; exact (Matrix.l2_opNorm_toEuclideanCLM M).symm

lemma spec_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : n → ℂ, ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ n)‖ ≤
      c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖) : specNorm M ≤ c := by
  rw [spec_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  exact h (WithLp.ofLp x)

lemma spec_ge {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (v : n → ℂ)
    (hv : (WithLp.toLp 2 v : EuclideanSpace ℂ n) ≠ 0) (c : ℝ)
    (h : c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ≤ ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ n)‖) :
    c ≤ specNorm M := by
  rw [spec_eq]
  have h2 := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 v)
  have hpos : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := norm_pos_iff.mpr hv
  have h3 : c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ≤
      ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M)‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ :=
    le_trans h h2
  exact le_of_mul_le_mul_right h3 hpos

section hist
variable (κ : ℝ) (m : ℕ) (z : Fin m → Bool)

lemma histL_pos (hκ : 4 ≤ κ) : 0 < histL κ m := by
  unfold histL histEll
  have : 0 < ⌈8 * κ⌉₊ := Nat.ceil_pos.mpr (by linarith)
  omega

lemma ell_pos (hκ : 4 ≤ κ) : 1 ≤ histEll κ := by
  unfold histEll
  exact Nat.ceil_pos.mpr (by linarith)

/-- The predecessor of a basis state under `B_z`. -/
noncomputable def prev (hκ : 4 ≤ κ) (p : Fin (histL κ m) × Bool) : Fin (histL κ m) × Bool :=
  (⟨((p.1 : ℕ) + histL κ m - 1) % histL κ m, Nat.mod_lt _ (histL_pos κ m hκ)⟩,
    xor p.2 (histFlip (histEll κ) m z (((p.1 : ℕ) + histL κ m - 1) % histL κ m)))

lemma B_apply (hκ : 4 ≤ κ) (v : Fin (histL κ m) × Bool → ℂ) (p : Fin (histL κ m) × Bool) :
    (histB κ m z *ᵥ v) p = v (prev κ m z hκ p) := by
  simp only [Matrix.mulVec, dotProduct, histB, Matrix.of_apply]
  rw [Finset.sum_eq_single (prev κ m z hκ p)]
  · rw [if_pos]
    · simp
    · constructor
      · simp only [prev]
        exact (modA _ _ p.1.isLt).symm
      · simp [prev]
  · intro q _ hq
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hq
    have e1 : (q.1 : ℕ) = ((p.1 : ℕ) + histL κ m - 1) % histL κ m := modB _ _ _ q.1.isLt p.1.isLt h1
    have e1' : q.1 = (prev κ m z hκ p).1 := Fin.ext e1
    refine Prod.ext e1' ?_
    simp only [prev]
    rw [h2, ← e1]
    simp
  · simp

lemma histL_eq : histL κ m = 2 * histEll κ + 2 * m := rfl

lemma gauge_prev (hκ : 4 ≤ κ) (p : Fin (histL κ m) × Bool) :
    ((prev κ m z hκ p).2 = wacc (histEll κ) z (prev κ m z hκ p).1) ↔ (p.2 = wacc (histEll κ) z p.1) := by
  have hℓ := ell_pos κ hκ
  set t' := ((p.1 : ℕ) + histL κ m - 1) % histL κ m with ht'
  have ht'lt : t' < histL κ m := Nat.mod_lt _ (histL_pos κ m hκ)
  have hstep := wacc_step (histEll κ) z hℓ t' (by rw [← histL_eq]; exact ht'lt)
  rw [← histL_eq, ht', modA _ _ p.1.isLt] at hstep
  simp only [prev]
  rw [← ht', hstep]
  cases p.2 <;> cases histFlip (histEll κ) m z t' <;> cases wacc (histEll κ) z t' <;> simp

/-- The cyclic sum `S_t = Σ_{k<L} λ^k [ (t − k) mod L < ℓ ]`. -/
noncomputable def Ssum (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (histL κ m), histLambda κ ^ k *
    (if (t + histL κ m - k) % histL κ m < histEll κ then 1 else 0)

lemma Ssum_rec (hκ : 4 ≤ κ) (t : ℕ) (ht : t < histL κ m) :
    Ssum κ m t - histLambda κ * Ssum κ m ((t + histL κ m - 1) % histL κ m) =
      (1 - histLambda κ ^ histL κ m) * (if t < histEll κ then 1 else 0) := by
  set N := histL κ m with hN
  set ℓ := histEll κ
  set lam := histLambda κ
  have hNpos : 0 < N := histL_pos κ m hκ
  let g : ℕ → ℝ := fun k => lam ^ k * (if (t + N - k) % N < ℓ then 1 else 0)
  have h1 : Ssum κ m t = ∑ k ∈ Finset.range N, g k := rfl
  have h2 : lam * Ssum κ m ((t + N - 1) % N) = ∑ k ∈ Finset.range N, g (k + 1) := by
    unfold Ssum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    have hmod : ((t + N - 1) % N + N - k) % N = (t + N - (k + 1)) % N := by
      rw [predMod N t ht]
      split_ifs with h0
      · subst h0
        rw [show N - 1 + N - k = (N - (k + 1)) + N by omega, Nat.add_mod_right]
        congr 1; omega
      · congr 1; omega
    simp only [g, ← hN]
    rw [hmod, pow_succ]
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
  · simp only [g, Nat.sub_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
    ring

lemma lam_pos (hκ : 4 ≤ κ) : 0 < histLambda κ := by
  unfold histLambda; apply div_pos <;> linarith

lemma lam_lt (hκ : 4 ≤ κ) : histLambda κ < 1 := by
  unfold histLambda; rw [div_lt_one (by linarith)]; linarith

lemma lamN_lt (hκ : 4 ≤ κ) : histLambda κ ^ histL κ m < 1 :=
  pow_lt_one₀ (lam_pos κ hκ).le (lam_lt κ hκ) (histL_pos κ m hκ).ne'

noncomputable def Acoef : ℝ :=
  (1 + histLambda κ) / (Real.sqrt (histEll κ) * (1 - histLambda κ ^ histL κ m))

noncomputable def cc (t : ℕ) : ℝ := Acoef κ m * Ssum κ m t

noncomputable def xv : Fin (histL κ m) × Bool → ℂ :=
  fun p => if p.2 = wacc (histEll κ) z p.1 then ((cc κ m p.1 : ℝ) : ℂ) else 0

lemma H_xv (hκ : 4 ≤ κ) : histH κ m z *ᵥ xv κ m z = WithLp.ofLp (histBvec κ m) := by
  have hℓ := ell_pos κ hκ
  have hl0 := lam_pos κ hκ
  have hlN := lamN_lt κ m hκ
  have hsq : 0 < Real.sqrt (histEll κ) := Real.sqrt_pos.mpr (by exact_mod_cast hℓ)
  funext p
  rw [histH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [B_apply κ m z hκ]
  have hrec := Ssum_rec κ m hκ p.1 p.1.isLt
  simp only [xv]
  have hg := gauge_prev κ m z hκ p
  simp only [hg]
  simp only [histBvec]
  by_cases hw : p.2 = wacc (histEll κ) z p.1
  · rw [if_pos hw, if_pos hw]
    have hcc : cc κ m p.1 - histLambda κ * cc κ m (prev κ m z hκ p).1 =
        (1 + histLambda κ) / Real.sqrt (histEll κ) * (if (p.1 : ℕ) < histEll κ then 1 else 0) := by
      simp only [cc, prev]
      rw [show Acoef κ m * Ssum κ m p.1 - histLambda κ * (Acoef κ m * Ssum κ m
          (((p.1 : ℕ) + histL κ m - 1) % histL κ m)) = Acoef κ m * (Ssum κ m p.1 - histLambda κ *
          Ssum κ m (((p.1 : ℕ) + histL κ m - 1) % histL κ m)) by ring, hrec]
      unfold Acoef
      have : 1 - histLambda κ ^ histL κ m ≠ 0 := by linarith
      field_simp
    have hcc' : ((cc κ m p.1 : ℝ) : ℂ) - ((histLambda κ : ℝ) : ℂ) * ((cc κ m (prev κ m z hκ p).1 : ℝ) : ℂ) =
        (((1 + histLambda κ) / Real.sqrt (histEll κ) * (if (p.1 : ℕ) < histEll κ then 1 else 0) : ℝ) : ℂ) := by
      rw [← hcc]; push_cast; ring
    rw [hcc']
    by_cases ht : (p.1 : ℕ) < histEll κ
    · have hw0 : p.2 = false := by rw [hw]; exact wacc_early _ z _ ht
      rw [if_pos ht, if_pos (show (p.1 : ℕ) < histEll κ ∧ p.2 = false from ⟨ht, hw0⟩)]
      have : (1 + histLambda κ) ≠ 0 := by linarith
      have h1c : (1 + (histLambda κ : ℂ)) ≠ 0 := by exact_mod_cast this
      have h2c : ((Real.sqrt (histEll κ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
      push_cast
      field_simp
    · rw [if_neg ht, if_neg (show ¬((p.1 : ℕ) < histEll κ ∧ p.2 = false) from fun h => ht h.1)]
      simp
  · rw [if_neg hw, if_neg hw]
    by_cases ht : (p.1 : ℕ) < histEll κ
    · have : ¬((p.1 : ℕ) < histEll κ ∧ p.2 = false) := by
        rintro ⟨_, h2⟩; apply hw; rw [h2, wacc_early _ z _ ht]
      rw [if_neg this]; simp
    · rw [if_neg (fun h => ht h.1)]; simp


lemma prev_inj (hκ : 4 ≤ κ) : Function.Injective (prev κ m z hκ) := by
  intro p p' h
  have h1 : (((p.1 : ℕ) + histL κ m - 1) % histL κ m) = (((p'.1 : ℕ) + histL κ m - 1) % histL κ m) := by
    have := congrArg (fun q => (q.1 : ℕ)) h
    simpa [prev] using this
  have e1 : p.1 = p'.1 := by
    apply Fin.ext
    rw [← modA _ _ p.1.isLt, ← modA _ _ p'.1.isLt, h1]
  have h2 := congrArg Prod.snd h
  simp only [prev, h1] at h2
  refine Prod.ext e1 ?_
  cases hp : p.2 <;> cases hp' : p'.2 <;> simp_all

lemma B_norm (hκ : 4 ≤ κ) (v : Fin (histL κ m) × Bool → ℂ) :
    ‖(WithLp.toLp 2 (histB κ m z *ᵥ v) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [B_apply κ m z hκ]
  exact Fintype.sum_bijective _ ((prev_inj κ m z hκ).bijective_of_finite) _ _ (fun _ => rfl)

lemma kappa_eq (hκ : 4 ≤ κ) : (1 + histLambda κ) / (1 - histLambda κ) = κ := by
  unfold histLambda
  have : κ + 1 ≠ 0 := by linarith
  have h2 : 1 - (κ - 1) / (κ + 1) ≠ 0 := by
    rw [show 1 - (κ - 1) / (κ + 1) = 2 / (κ + 1) by field_simp; ring]; positivity
  field_simp
  ring

lemma H_toLp (v : Fin (histL κ m) × Bool → ℂ) :
    (WithLp.toLp 2 (histH κ m z *ᵥ v) : EuclideanSpace ℂ (Fin (histL κ m) × Bool)) =
      (((1 + histLambda κ)⁻¹ : ℝ) : ℂ) • ((WithLp.toLp 2 v : EuclideanSpace ℂ _) -
        ((histLambda κ : ℝ) : ℂ) • (WithLp.toLp 2 (histB κ m z *ᵥ v) : EuclideanSpace ℂ _)) := by
  rw [histH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rfl

lemma H_upper (hκ : 4 ≤ κ) (v : Fin (histL κ m) × Bool → ℂ) :
    ‖(WithLp.toLp 2 (histH κ m z *ᵥ v) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ ≤
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ := by
  have hl0 := lam_pos κ hκ
  rw [H_toLp, norm_smul]
  have h1 := norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool))
    (((histLambda κ : ℝ) : ℂ) • (WithLp.toLp 2 (histB κ m z *ᵥ v) : EuclideanSpace ℂ _))
  rw [norm_smul, B_norm κ m z hκ, Complex.norm_real, Real.norm_of_nonneg hl0.le] at h1
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 + histLambda κ)⁻¹ * ‖_‖ ≤ (1 + histLambda κ)⁻¹ * ((1 + histLambda κ) * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = _ := by field_simp

lemma H_lower (hκ : 4 ≤ κ) (v : Fin (histL κ m) × Bool → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ ≤
      κ * ‖(WithLp.toLp 2 (histH κ m z *ᵥ v) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ := by
  have hl0 := lam_pos κ hκ
  have hl1 := lam_lt κ hκ
  rw [H_toLp, norm_smul]
  have h1 := norm_sub_norm_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool))
    (((histLambda κ : ℝ) : ℂ) • (WithLp.toLp 2 (histB κ m z *ᵥ v) : EuclideanSpace ℂ _))
  rw [norm_smul, B_norm κ m z hκ, Complex.norm_real, Real.norm_of_nonneg hl0.le] at h1
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hk' : κ * (1 - histLambda κ) = 1 + histLambda κ := by
    have := kappa_eq κ hκ
    rw [div_eq_iff (by linarith)] at this
    linarith
  set a := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖
  set b := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (histL κ m) × Bool)) -
    ((histLambda κ : ℝ) : ℂ) • (WithLp.toLp 2 (histB κ m z *ᵥ v) : EuclideanSpace ℂ _)‖
  have : κ * ((1 + histLambda κ)⁻¹ * b) = κ * b / (1 + histLambda κ) := by
    field_simp
  rw [this, le_div_iff₀ (by linarith)]
  have hκ0 : 0 ≤ κ := by linarith
  have := mul_le_mul_of_nonneg_left h1 hκ0
  have e : κ * (a - histLambda κ * a) = a * (1 + histLambda κ) := by rw [← hk']; ring
  linarith


noncomputable def vp : Fin (histL κ m) × Bool → ℂ :=
  fun p => if p.2 = wacc (histEll κ) z p.1 then 1 else 0

noncomputable def vm : Fin (histL κ m) × Bool → ℂ :=
  fun p => if p.2 = wacc (histEll κ) z p.1 then (-1 : ℂ) ^ (p.1 : ℕ) else 0

lemma B_vp (hκ : 4 ≤ κ) : histB κ m z *ᵥ vp κ m z = vp κ m z := by
  funext p
  rw [B_apply κ m z hκ]
  have hg := gauge_prev κ m z hκ p
  simp only [vp, hg]

lemma sign_prev (hκ : 4 ≤ κ) (t : ℕ) (ht : t < histL κ m) :
    (-1 : ℂ) ^ ((t + histL κ m - 1) % histL κ m) = -(-1 : ℂ) ^ t := by
  rw [predMod _ t ht]
  split_ifs with h
  · subst h
    have hℓ := ell_pos κ hκ
    rw [histL_eq, show 2 * histEll κ + 2 * m - 1 = 2 * (histEll κ + m - 1) + 1 by omega, pow_succ,
      pow_mul]
    simp
  · rw [show t = (t - 1) + 1 by omega, pow_succ]
    simp

lemma B_vm (hκ : 4 ≤ κ) : histB κ m z *ᵥ vm κ m z = -vm κ m z := by
  funext p
  rw [B_apply κ m z hκ]
  have hg := gauge_prev κ m z hκ p
  simp only [vm, hg, Pi.neg_apply]
  split_ifs
  · simp only [prev]; exact sign_prev κ m hκ p.1 p.1.isLt
  · simp

lemma H_fun (v : Fin (histL κ m) × Bool → ℂ) :
    histH κ m z *ᵥ v = (((1 + histLambda κ)⁻¹ : ℝ) : ℂ) • (v - ((histLambda κ : ℝ) : ℂ) • (histB κ m z *ᵥ v)) := by
  rw [histH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

lemma H_vm (hκ : 4 ≤ κ) : histH κ m z *ᵥ vm κ m z = vm κ m z := by
  have hl0 := lam_pos κ hκ
  rw [H_fun, B_vm κ m z hκ, smul_neg, sub_neg_eq_add]
  have : vm κ m z + ((histLambda κ : ℝ) : ℂ) • vm κ m z = (((1 + histLambda κ) : ℝ) : ℂ) • vm κ m z := by
    rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul]
  rw [this, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one, one_smul]

lemma H_vp (hκ : 4 ≤ κ) : histH κ m z *ᵥ vp κ m z = ((κ⁻¹ : ℝ) : ℂ) • vp κ m z := by
  have hl0 := lam_pos κ hκ
  have hl1 := lam_lt κ hκ
  rw [H_fun, B_vp κ m z hκ]
  have : vp κ m z - ((histLambda κ : ℝ) : ℂ) • vp κ m z = (((1 - histLambda κ) : ℝ) : ℂ) • vp κ m z := by
    rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
  rw [this, smul_smul, ← Complex.ofReal_mul]
  congr 2
  have hk' : κ * (1 - histLambda κ) = 1 + histLambda κ := by
    have := kappa_eq κ hκ
    rw [div_eq_iff (by linarith)] at this
    linarith
  have hκ0 : κ ≠ 0 := by linarith
  have h1l : 1 + histLambda κ ≠ 0 := by linarith
  field_simp
  linarith

lemma vp_ne (hκ : 4 ≤ κ) : (WithLp.toLp 2 (vp κ m z) : EuclideanSpace ℂ (Fin (histL κ m) × Bool)) ≠ 0 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℂ (Fin (histL κ m) × Bool) => x (⟨0, histL_pos κ m hκ⟩, false)) h
  simp [vp, wacc] at this

lemma vm_ne (hκ : 4 ≤ κ) : (WithLp.toLp 2 (vm κ m z) : EuclideanSpace ℂ (Fin (histL κ m) × Bool)) ≠ 0 := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℂ (Fin (histL κ m) × Bool) => x (⟨0, histL_pos κ m hκ⟩, false)) h
  simp [vm, wacc] at this

lemma H_unit (hκ : 4 ≤ κ) : IsUnit (histH κ m z) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : histH κ m z *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]; exact hvw
  have := H_lower κ m z hκ (v - w)
  rw [h0] at this
  have h1 : ‖(WithLp.toLp 2 (v - w) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ ≤ 0 := by
    simpa using this
  have h2 : (WithLp.toLp 2 (v - w) : EuclideanSpace ℂ (Fin (histL κ m) × Bool)) = 0 :=
    norm_le_zero_iff.mp h1
  have h3 : v - w = 0 := by
    have := congrArg WithLp.ofLp h2; simpa using this
  exact sub_eq_zero.mp h3


lemma specH (hκ : 4 ≤ κ) : specNorm (histH κ m z) = 1 := by
  apply le_antisymm
  · exact spec_le _ 1 zero_le_one (fun v => by rw [one_mul]; exact H_upper κ m z hκ v)
  · apply spec_ge _ (vm κ m z) (vm_ne κ m z hκ) 1
    rw [H_vm κ m z hκ, one_mul]

lemma HHinv (hκ : 4 ≤ κ) : histH κ m z * (histH κ m z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (H_unit κ m z hκ))

lemma HinvH (hκ : 4 ≤ κ) : (histH κ m z)⁻¹ * histH κ m z = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (H_unit κ m z hκ))

lemma specHinv (hκ : 4 ≤ κ) : specNorm (histH κ m z)⁻¹ = κ := by
  apply le_antisymm
  · apply spec_le _ κ (by linarith)
    intro u
    have := H_lower κ m z hκ ((histH κ m z)⁻¹ *ᵥ u)
    rwa [Matrix.mulVec_mulVec, HHinv κ m z hκ, Matrix.one_mulVec] at this
  · apply spec_ge _ (vp κ m z) (vp_ne κ m z hκ) κ
    have h1 : (histH κ m z)⁻¹ *ᵥ vp κ m z = ((κ : ℝ) : ℂ) • vp κ m z := by
      have h2 : (histH κ m z)⁻¹ *ᵥ (histH κ m z *ᵥ vp κ m z) = vp κ m z := by
        rw [Matrix.mulVec_mulVec, HinvH κ m z hκ, Matrix.one_mulVec]
      rw [H_vp κ m z hκ, Matrix.mulVec_smul] at h2
      have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast (show κ ≠ 0 by linarith)
      rw [Complex.ofReal_inv] at h2
      calc (histH κ m z)⁻¹ *ᵥ vp κ m z = (κ : ℂ) • ((κ : ℂ)⁻¹ • ((histH κ m z)⁻¹ *ᵥ vp κ m z)) := by
            rw [smul_smul, mul_inv_cancel₀ hκ0, one_smul]
        _ = (κ : ℂ) • vp κ m z := by rw [h2]
    rw [h1, WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

lemma Hinv_b (hκ : 4 ≤ κ) : (histH κ m z)⁻¹ *ᵥ WithLp.ofLp (histBvec κ m) = xv κ m z := by
  rw [← H_xv κ m z hκ, Matrix.mulVec_mulVec, HinvH κ m z hκ, Matrix.one_mulVec]

lemma xv_normsq :
    ‖(WithLp.toLp 2 (xv κ m z) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ ^ 2 =
      ∑ t : Fin (histL κ m), cc κ m t ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_bool]
  simp only [xv]
  cases h : wacc (histEll κ) z t <;> simp [Complex.norm_real, sq_abs]


lemma one_sub_lam (hκ : 4 ≤ κ) : 1 - histLambda κ = 2 / (κ + 1) := by
  unfold histLambda; field_simp; ring

lemma one_add_lam (hκ : 4 ≤ κ) : 1 + histLambda κ = 2 * κ / (κ + 1) := by
  unfold histLambda; field_simp; ring

lemma ell_ge (hκ : 4 ≤ κ) : 8 * κ ≤ (histEll κ : ℝ) := Nat.le_ceil _

lemma ell_le (hκ : 4 ≤ κ) : (histEll κ : ℝ) ≤ 8 * κ + 1 :=
  (Nat.ceil_lt_add_one (by linarith)).le

lemma ell_delta (hκ : 4 ≤ κ) : 8 ≤ (histEll κ : ℝ) * (1 - histLambda κ) := by
  rw [one_sub_lam κ hκ]
  have h := ell_ge κ hκ
  rw [show (histEll κ : ℝ) * (2 / (κ + 1)) = 2 * (histEll κ : ℝ) / (κ + 1) by ring, le_div_iff₀ (by linarith)]
  nlinarith

lemma ell_sq (hκ : 4 ≤ κ) : (histEll κ : ℝ) * (1 - histLambda κ ^ 2) ≤ 32 := by
  have e : 1 - histLambda κ ^ 2 = (1 - histLambda κ) * (1 + histLambda κ) := by ring
  rw [e, one_sub_lam κ hκ, one_add_lam κ hκ]
  have h := ell_le κ hκ
  have h0 : (0 : ℝ) ≤ histEll κ := Nat.cast_nonneg _
  rw [show (histEll κ : ℝ) * (2 / (κ + 1) * (2 * κ / (κ + 1))) = 4 * κ * (histEll κ : ℝ) / (κ + 1) ^ 2 by
    field_simp; ring, div_le_iff₀ (by positivity)]
  nlinarith

lemma lam_ell (hκ : 4 ≤ κ) : histLambda κ ^ histEll κ ≤ 1 / 2 := by
  have hl0 := lam_pos κ hκ
  have hl1 := lam_lt κ hκ
  set δ := 1 - histLambda κ with hδ
  have hδ0 : 0 < δ := by linarith
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) (histEll κ)
  have hd := ell_delta κ hκ
  have hprod : (histLambda κ * (1 + δ)) ^ histEll κ ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    nlinarith
  rw [mul_pow] at hprod
  have hpos : 0 < (1 + δ) ^ histEll κ := by positivity
  have : histLambda κ ^ histEll κ * (1 + (histEll κ : ℝ) * δ) ≤ 1 := by
    calc histLambda κ ^ histEll κ * (1 + (histEll κ : ℝ) * δ) ≤
        histLambda κ ^ histEll κ * (1 + δ) ^ histEll κ :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 1 := hprod
  nlinarith [pow_nonneg hl0.le (histEll κ)]

lemma Ssum_nonneg (hκ : 4 ≤ κ) (t : ℕ) : 0 ≤ Ssum κ m t := by
  unfold Ssum
  apply Finset.sum_nonneg; intro k _
  apply mul_nonneg (pow_nonneg (lam_pos κ hκ).le _)
  split_ifs <;> norm_num

lemma Ssum_ge (hκ : 4 ≤ κ) (t : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range (histL κ m))
    (hk : ∀ k ∈ s, (t + histL κ m - k) % histL κ m < histEll κ) :
    ∑ k ∈ s, histLambda κ ^ k ≤ Ssum κ m t := by
  unfold Ssum
  calc ∑ k ∈ s, histLambda κ ^ k = ∑ k ∈ s, histLambda κ ^ k *
      (if (t + histL κ m - k) % histL κ m < histEll κ then 1 else 0) := by
        apply Finset.sum_congr rfl; intro k hks; rw [if_pos (hk k hks), mul_one]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro k _ _
        apply mul_nonneg (pow_nonneg (lam_pos κ hκ).le _)
        split_ifs <;> norm_num

lemma Acoef_ge (hκ : 4 ≤ κ) : (1 + histLambda κ) / Real.sqrt (histEll κ) ≤ Acoef κ m := by
  have hl0 := lam_pos κ hκ
  have hlN := lamN_lt κ m hκ
  have hsq : 0 < Real.sqrt (histEll κ) := Real.sqrt_pos.mpr (by exact_mod_cast ell_pos κ hκ)
  unfold Acoef
  rw [div_le_div_iff₀ hsq (by have := pow_nonneg hl0.le (histL κ m); positivity)]
  have : 0 ≤ histLambda κ ^ histL κ m := pow_nonneg hl0.le _
  have hp : 0 ≤ (1 + histLambda κ) * Real.sqrt (histEll κ) * histLambda κ ^ histL κ m := by positivity
  nlinarith


lemma kappa_mul (hκ : 4 ≤ κ) : κ * (1 - histLambda κ) = 1 + histLambda κ := by
  have := kappa_eq κ hκ
  have hl1 := lam_lt κ hκ
  rw [div_eq_iff (by linarith)] at this
  linarith

lemma geom_lam (hκ : 4 ≤ κ) (n : ℕ) :
    ∑ k ∈ Finset.range n, histLambda κ ^ k = (1 - histLambda κ ^ n) / (1 - histLambda κ) := by
  have hl1 := lam_lt κ hκ
  rw [geom_sum_eq hl1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]

lemma cc_early (hκ : 4 ≤ κ) (t : ℕ) (ht : t < histEll κ) :
    κ * (1 - histLambda κ ^ (t + 1)) / Real.sqrt (histEll κ) ≤ cc κ m t := by
  have hl0 := lam_pos κ hκ
  have hl1 := lam_lt κ hκ
  have hsq : 0 < Real.sqrt (histEll κ) := Real.sqrt_pos.mpr (by exact_mod_cast ell_pos κ hκ)
  have hS := Ssum_ge κ m hκ t (Finset.range (t + 1))
    (by intro k hk; simp only [Finset.mem_range] at hk ⊢; rw [histL_eq]; omega)
    (by
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [show t + histL κ m - k = (t - k) + histL κ m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by rw [histL_eq]; omega)]
      omega)
  rw [geom_lam κ hκ] at hS
  have hA := Acoef_ge κ m hκ
  have hg0 : 0 ≤ (1 - histLambda κ ^ (t + 1)) / (1 - histLambda κ) := by
    apply div_nonneg _ (by linarith)
    have := pow_le_one₀ hl0.le hl1.le (n := t + 1); linarith
  calc κ * (1 - histLambda κ ^ (t + 1)) / Real.sqrt (histEll κ) =
      (1 + histLambda κ) / Real.sqrt (histEll κ) * ((1 - histLambda κ ^ (t + 1)) / (1 - histLambda κ)) := by
        have hne : 1 - histLambda κ ≠ 0 := by linarith
        rw [← kappa_mul κ hκ]; field_simp
    _ ≤ Acoef κ m * Ssum κ m t :=
        mul_le_mul hA hS hg0 (le_trans (by positivity) hA)
    _ = cc κ m t := rfl

lemma cc_T (hκ : 4 ≤ κ) (s : ℕ) (hs : s < histEll κ) :
    κ * histLambda κ ^ (m + s) * (1 - histLambda κ ^ histEll κ) / Real.sqrt (histEll κ) ≤
      cc κ m (histEll κ + m - 1 + s) := by
  have hl0 := lam_pos κ hκ
  have hl1 := lam_lt κ hκ
  have hℓ := ell_pos κ hκ
  have hsq : 0 < Real.sqrt (histEll κ) := Real.sqrt_pos.mpr (by exact_mod_cast hℓ)
  set t := histEll κ + m - 1 + s with ht
  have hS := Ssum_ge κ m hκ t (Finset.Ico (m + s) (m + s + histEll κ))
    (by intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; rw [histL_eq]; omega)
    (by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [show t + histL κ m - k = (t - k) + histL κ m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by rw [histL_eq]; omega)]
      omega)
  rw [Finset.sum_Ico_eq_sum_range, show m + s + histEll κ - (m + s) = histEll κ by omega] at hS
  simp only [pow_add] at hS
  rw [← Finset.mul_sum, geom_lam κ hκ] at hS
  have hA := Acoef_ge κ m hκ
  have hg0 : 0 ≤ histLambda κ ^ m * histLambda κ ^ s * ((1 - histLambda κ ^ histEll κ) / (1 - histLambda κ)) := by
    apply mul_nonneg (by positivity)
    apply div_nonneg _ (by linarith)
    have := pow_le_one₀ hl0.le hl1.le (n := histEll κ); linarith
  calc κ * histLambda κ ^ (m + s) * (1 - histLambda κ ^ histEll κ) / Real.sqrt (histEll κ) =
      (1 + histLambda κ) / Real.sqrt (histEll κ) *
        (histLambda κ ^ m * histLambda κ ^ s * ((1 - histLambda κ ^ histEll κ) / (1 - histLambda κ))) := by
        have hne : 1 - histLambda κ ≠ 0 := by linarith
        rw [← kappa_mul κ hκ, pow_add]; field_simp
    _ ≤ Acoef κ m * Ssum κ m t :=
        mul_le_mul hA hS hg0 (le_trans (by positivity) hA)
    _ = cc κ m t := rfl


lemma ell_le_L : histEll κ ≤ histL κ m := by rw [histL_eq]; omega

lemma norm_lower (hκ : 4 ≤ κ) : κ ^ 2 / 4 ≤ ∑ t : Fin (histL κ m), cc κ m t ^ 2 := by
  have hl0 := lam_pos κ hκ
  have hl1 := lam_lt κ hκ
  have hℓ := ell_pos κ hκ
  have hℓr : (1 : ℝ) ≤ histEll κ := by exact_mod_cast hℓ
  have hd := ell_delta κ hκ
  rw [Fin.sum_univ_eq_sum_range (fun t => cc κ m t ^ 2) (histL κ m)]
  have hsub : ∑ t ∈ Finset.range (histEll κ), cc κ m t ^ 2 ≤ ∑ t ∈ Finset.range (histL κ m), cc κ m t ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (ell_le_L κ m))
      (fun _ _ _ => sq_nonneg _)
  have hterm : ∀ t ∈ Finset.range (histEll κ),
      κ ^ 2 / histEll κ * (1 - 2 * histLambda κ ^ (t + 1)) ≤ cc κ m t ^ 2 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h1 := cc_early κ m hκ t ht
    have hx : histLambda κ ^ (t + 1) ≤ 1 := pow_le_one₀ hl0.le hl1.le
    have hq0 : 0 ≤ κ * (1 - histLambda κ ^ (t + 1)) / Real.sqrt (histEll κ) := by
      apply div_nonneg _ (Real.sqrt_nonneg _); apply mul_nonneg (by linarith); linarith
    have h2 := pow_le_pow_left₀ hq0 h1 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)] at h2
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : 0 ≤ (histLambda κ ^ (t + 1)) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg κ]
  have hgs : ∑ t ∈ Finset.range (histEll κ), histLambda κ ^ (t + 1) ≤ 1 / (1 - histLambda κ) := by
    simp only [pow_succ]
    rw [← Finset.sum_mul, geom_lam κ hκ]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
    have : 0 ≤ histLambda κ ^ histEll κ := pow_nonneg hl0.le _
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum] at hsum
  have hfin : κ ^ 2 / 4 ≤ κ ^ 2 / histEll κ * (histEll κ - 2 * (1 / (1 - histLambda κ))) := by
    have h3 : 2 * (1 / (1 - histLambda κ)) ≤ 3 / 4 * histEll κ := by
      rw [show 2 * (1 / (1 - histLambda κ)) = 2 / (1 - histLambda κ) by ring, div_le_iff₀ (by linarith)]
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg κ]
  have h4 : κ ^ 2 / histEll κ * (histEll κ - 2 * (1 / (1 - histLambda κ))) ≤
      κ ^ 2 / histEll κ * (histEll κ - 2 * ∑ t ∈ Finset.range (histEll κ), histLambda κ ^ (t + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith

lemma mass_lower (hκ : 4 ≤ κ) :
    κ ^ 2 * histLambda κ ^ (2 * m) * (3 / 512) ≤
      ∑ t : Fin (histL κ m), (if histT (histEll κ) m t then cc κ m t ^ 2 else 0) := by
  have hl0 := lam_pos κ hκ
  have hl1 := lam_lt κ hκ
  have hℓ := ell_pos κ hκ
  have hℓr : (1 : ℝ) ≤ histEll κ := by exact_mod_cast hℓ
  rw [Fin.sum_univ_eq_sum_range (fun t => if histT (histEll κ) m t then cc κ m t ^ 2 else 0) (histL κ m)]
  set a := histEll κ + m - 1 with ha
  have hsub : ∑ t ∈ Finset.Ico a (a + histEll κ), (if histT (histEll κ) m t then cc κ m t ^ 2 else 0) ≤
      ∑ t ∈ Finset.range (histL κ m), (if histT (histEll κ) m t then cc κ m t ^ 2 else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; rw [histL_eq]; omega
    · intro t _ _; split_ifs <;> positivity
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hsub
  have hterm : ∀ s ∈ Finset.range (histEll κ),
      κ ^ 2 * histLambda κ ^ (2 * m) * (1 - histLambda κ ^ histEll κ) ^ 2 / histEll κ * (histLambda κ ^ 2) ^ s ≤
        (if histT (histEll κ) m (a + s) then cc κ m (a + s) ^ 2 else 0) := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [if_pos (by simp only [histT]; omega)]
    have h1 := cc_T κ m hκ s hs
    have hx : histLambda κ ^ histEll κ ≤ 1 := pow_le_one₀ hl0.le hl1.le
    have hq0 : 0 ≤ κ * histLambda κ ^ (m + s) * (1 - histLambda κ ^ histEll κ) / Real.sqrt (histEll κ) := by
      apply div_nonneg _ (Real.sqrt_nonneg _)
      apply mul_nonneg (mul_nonneg (by linarith) (by positivity)); linarith
    have h2 := pow_le_pow_left₀ hq0 h1 2
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [← pow_mul, ← pow_mul]
    rw [show (m + s) * 2 = 2 * m + 2 * s by ring, pow_add]
    ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, geom_sum_eq (by nlinarith : histLambda κ ^ 2 ≠ 1)] at hsum
  have hlℓ := lam_ell κ hκ
  have hsq := ell_sq κ hκ
  have hx0 : 0 ≤ histLambda κ ^ histEll κ := pow_nonneg hl0.le _
  have hgeom : 3 / 4 * (histEll κ : ℝ) / 32 ≤ ((histLambda κ ^ 2) ^ histEll κ - 1) / (histLambda κ ^ 2 - 1) := by
    rw [← pow_mul, mul_comm 2, pow_mul]
    have hd : 0 < 1 - histLambda κ ^ 2 := by nlinarith
    rw [show ((histLambda κ ^ histEll κ) ^ 2 - 1) / (histLambda κ ^ 2 - 1) =
      (1 - (histLambda κ ^ histEll κ) ^ 2) / (1 - histLambda κ ^ 2) by
        rw [← neg_div_neg_eq]; ring_nf, le_div_iff₀ hd]
    nlinarith
  have hX : 0 ≤ κ ^ 2 * histLambda κ ^ (2 * m) := by positivity
  have hY : 1 / 4 ≤ (1 - histLambda κ ^ histEll κ) ^ 2 := by nlinarith
  calc κ ^ 2 * histLambda κ ^ (2 * m) * (3 / 512) ≤
      κ ^ 2 * histLambda κ ^ (2 * m) * (1 - histLambda κ ^ histEll κ) ^ 2 / histEll κ *
        (3 / 4 * (histEll κ : ℝ) / 32) := by
        rw [show κ ^ 2 * histLambda κ ^ (2 * m) * (1 - histLambda κ ^ histEll κ) ^ 2 / histEll κ *
          (3 / 4 * (histEll κ : ℝ) / 32) = κ ^ 2 * histLambda κ ^ (2 * m) * ((1 - histLambda κ ^ histEll κ) ^ 2 * (3 / 128)) by
            field_simp; ring]
        apply mul_le_mul_of_nonneg_left _ hX
        nlinarith
    _ ≤ κ ^ 2 * histLambda κ ^ (2 * m) * (1 - histLambda κ ^ histEll κ) ^ 2 / histEll κ *
        (((histLambda κ ^ 2) ^ histEll κ - 1) / (histLambda κ ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ _ := le_trans hsum hsub


lemma b_norm (hκ : 4 ≤ κ) : ‖histBvec κ m‖ = 1 := by
  have hℓ := ell_pos κ hκ
  have hℓr : (0 : ℝ) < histEll κ := by exact_mod_cast hℓ
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_prod_type]
  have : ∀ t : Fin (histL κ m), ∑ w : Bool, ‖(histBvec κ m) (t, w)‖ ^ 2 =
      if (t : ℕ) < histEll κ then 1 / (histEll κ : ℝ) else 0 := by
    intro t
    have hT : (histBvec κ m) (t, true) = 0 := by simp [histBvec]
    have hF : (histBvec κ m) (t, false) =
        if (t : ℕ) < histEll κ then (((Real.sqrt (histEll κ))⁻¹ : ℝ) : ℂ) else 0 := by
      simp [histBvec]
    rw [Fintype.sum_bool, hT, hF, norm_zero]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hℓr.le]; simp
    · simp
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < histEll κ then 1 / (histEll κ : ℝ) else 0) (histL κ m),
    ← Finset.sum_filter]
  have : (Finset.range (histL κ m)).filter (fun t => t < histEll κ) = Finset.range (histEll κ) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨lt_of_lt_of_le h (ell_le_L κ m), h⟩
  rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma act_eq (hκ : 4 ≤ κ) : act (histH κ m z)⁻¹ (histBvec κ m) = WithLp.toLp 2 (xv κ m z) := by
  unfold act
  rw [Hinv_b κ m z hκ]

lemma xv_upper (hκ : 4 ≤ κ) :
    ‖(WithLp.toLp 2 (xv κ m z) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ ≤ κ := by
  have := H_lower κ m z hκ (xv κ m z)
  rw [H_xv κ m z hκ] at this
  have hb : ‖(WithLp.toLp 2 (WithLp.ofLp (histBvec κ m)) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ = 1 := by
    rw [WithLp.toLp_ofLp]; exact b_norm κ m hκ
  rw [hb, mul_one] at this
  exact this

lemma xv_lower (hκ : 4 ≤ κ) :
    κ / 2 ≤ ‖(WithLp.toLp 2 (xv κ m z) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ := by
  have h1 := norm_lower κ m hκ
  rw [← xv_normsq κ m z] at h1
  have h2 : (κ / 2) ^ 2 ≤ ‖(WithLp.toLp 2 (xv κ m z) : EuclideanSpace ℂ (Fin (histL κ m) × Bool))‖ ^ 2 := by
    rw [div_pow]; linarith
  exact (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) (by norm_num)).mp h2

end hist

end L63

open L63

theorem solution (κ : ℝ) (m : ℕ) (hκ : 4 ≤ κ) (hm : 1 ≤ m) :
    (∀ z : Fin m → Bool,
      specNorm (histH κ m z) = 1 ∧ IsUnit (histH κ m z) ∧ specNorm (histH κ m z)⁻¹ = κ ∧
      κ / 2 ≤ ‖act (histH κ m z)⁻¹ (histBvec κ m)‖ ∧ ‖act (histH κ m z)⁻¹ (histBvec κ m)‖ ≤ κ) ∧
    (∀ z z' : Fin m → Bool,
      ‖act (histH κ m z)⁻¹ (histBvec κ m)‖ = ‖act (histH κ m z')⁻¹ (histBvec κ m)‖) ∧
    ∀ z : Fin m → Bool,
      histLambda κ ^ (2 * m) / 256 ≤
        ∑ p : Fin (histL κ m) × Bool,
          (if histT (histEll κ) m p.1 then
            ‖normalizedVec (act (histH κ m z)⁻¹ (histBvec κ m)) p‖ ^ 2 else 0) ∧
      ∀ j : Fin (histL κ m), histT (histEll κ) m j →
        normalizedVec (act (histH κ m z)⁻¹ (histBvec κ m)) (j, !parity z) = 0 := by
  refine ⟨fun z => ⟨specH κ m z hκ, H_unit κ m z hκ, specHinv κ m z hκ, ?_, ?_⟩, fun z z' => ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [act_eq κ m z hκ]; exact xv_lower κ m z hκ
  · rw [act_eq κ m z hκ]; exact xv_upper κ m z hκ
  · rw [act_eq κ m z hκ, act_eq κ m z' hκ]
    have h1 := xv_normsq κ m z
    have h2 := xv_normsq κ m z'
    rw [← h2] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1
  · rw [act_eq κ m z hκ]
    set y : EuclideanSpace ℂ (Fin (histL κ m) × Bool) := WithLp.toLp 2 (xv κ m z) with hy
    have hyl := xv_lower κ m z hκ
    have hyu := xv_upper κ m z hκ
    rw [← hy] at hyl hyu
    have hypos : 0 < ‖y‖ := by linarith
    have hl0 := lam_pos κ hκ
    have hrow : ∀ t : Fin (histL κ m), ∑ w : Bool,
        (if histT (histEll κ) m (t, w).1 then ‖normalizedVec y (t, w)‖ ^ 2 else 0) =
        ‖y‖⁻¹ ^ 2 * (if histT (histEll κ) m t then cc κ m t ^ 2 else 0) := by
      intro t
      rw [Fintype.sum_bool]
      simp only [normalizedVec, hy]
      split_ifs with hT
      · simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        rw [← mul_add]
        congr 1
        simp only [xv]
        cases h : wacc (histEll κ) z t <;> simp [Complex.norm_real, sq_abs]
      · simp
    rw [Fintype.sum_prod_type]
    simp only [hrow]
    rw [← Finset.mul_sum]
    have hm := mass_lower κ m hκ
    have hX : 0 ≤ histLambda κ ^ (2 * m) := by positivity
    have hk2 : ‖y‖ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyu 2
    rw [inv_pow]
    rw [le_inv_mul_iff₀ (by positivity)]
    calc ‖y‖ ^ 2 * (histLambda κ ^ (2 * m) / 256) ≤ κ ^ 2 * (histLambda κ ^ (2 * m) / 256) :=
          mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ ≤ κ ^ 2 * histLambda κ ^ (2 * m) * (3 / 512) := by nlinarith [sq_nonneg κ]
      _ ≤ _ := hm
  · intro j hj
    rw [act_eq κ m z hκ]
    simp only [normalizedVec, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]
    have hℓ := ell_pos κ hκ
    have hw : wacc (histEll κ) z j = parity z := wacc_T (histEll κ) z hℓ j hj.1 hj.2
    simp only [xv]
    rw [if_neg]
    · simp
    · rw [hw]; cases parity z <;> simp
