-- Prove2me | solution 1 for NuclearTensor.Membership.claim_4_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T21:11:18.328979+00:00
-- url     : https://prove2.me/submissions/8be79aed-a64d-4b90-b740-f691c96ec93a

import Definitions.hex_a6.hex_d3.Def_NuclearTensor_Membership_Optimization

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal
open NuclearTensor.Membership

lemma nt_outer_apply {a b : ℕ} (u : Vec a) (v : Vec b) (i : Fin (a * b)) :
    outer u v i = entry u (i.val / b) * entry v (i.val % b) := rfl

lemma nt_outer_sub {a b : ℕ} (p q : Vec a) (x : Vec b) :
    outer (p - q) x = outer p x - outer q x := by
  ext i
  simp only [nt_outer_apply, PiLp.sub_apply, entry]
  split_ifs <;> simp [sub_mul]

lemma nt_outer_zero {a b : ℕ} (x : Vec b) : outer (0 : Vec a) x = 0 := by
  ext i
  simp only [nt_outer_apply, PiLp.zero_apply, entry]
  split_ifs <;> simp

lemma nt_outer_norm {a b : ℕ} (u : Vec a) (v : Vec b) : ‖outer u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h : ‖outer u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul_sum, ← Finset.sum_product', ← (finProdFinEquiv).sum_comp]
    refine Finset.sum_congr rfl ?_
    rintro ⟨j, k⟩ _
    have hk := k.isLt
    have hj := j.isLt
    have e1 : ((finProdFinEquiv (j, k)).val) / b = j.val := by
      simp [finProdFinEquiv]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    have e2 : ((finProdFinEquiv (j, k)).val) % b = k.val := by
      simp [finProdFinEquiv]
      exact Nat.mod_eq_of_lt hk
    rw [nt_outer_apply, e1, e2]
    simp only [entry, dif_pos hj, dif_pos hk, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
  exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h)

theorem solution (a b : ℕ) (T : Vec (a * b)) (hT : ‖T‖ ≤ 1)
    (K : Set (Vec b)) (hcompact : IsCompact K) (hne : K.Nonempty)
    (hball : K ⊆ unitBall b) :
    LipschitzWith 1 (terminalObjective T K) := by
  have gdiff : ∀ x ∈ K, ∀ p q : Vec a,
      inner ℝ T (outer p x) ≤ inner ℝ T (outer q x) + dist p q := by
    intro x hx p q
    have hx1 : ‖x‖ ≤ 1 := hball hx
    have e : inner ℝ T (outer p x) - inner ℝ T (outer q x) = inner ℝ T (outer (p - q) x) := by
      rw [nt_outer_sub, inner_sub_right]
    have h1 : inner ℝ T (outer (p - q) x) ≤ ‖T‖ * ‖outer (p - q) x‖ := real_inner_le_norm _ _
    have h2 := nt_outer_norm (p - q) x
    have h3 := mul_le_mul hT (h2.trans (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
    rw [dist_eq_norm]
    linarith
  have bdd : ∀ q : Vec a, BddAbove ((fun x => inner ℝ T (outer q x)) '' K) := by
    intro q
    refine ⟨‖q‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := gdiff x hx q 0
    simpa [nt_outer_zero] using this
  apply LipschitzWith.of_le_add
  intro p q
  unfold terminalObjective
  apply csSup_le (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  have := gdiff x hx p q
  have h3 : inner ℝ T (outer q x) ≤ sSup ((fun x => inner ℝ T (outer q x)) '' K) :=
    le_csSup (bdd q) ⟨x, hx, rfl⟩
  linarith
