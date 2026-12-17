-- Prove2me | solution 1 for CumulantFermion.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:00:48.708425+00:00
-- url     : https://prove2.me/submissions/7b90d339-b8d5-415d-b7f2-147525bdd58b

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

open CumulantFermion

/-- **Schur test**: row and column sums of `|h_ij|` bounded by `N` give `‖h‖ ≤ N`. -/
private lemma schur_test {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (N : ℝ)
    (hN : 0 ≤ N) (hrow : ∀ i, ∑ j, ‖h i j‖ ≤ N) (hcol : ∀ j, ∑ i, ‖h i j‖ ≤ N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ ≤ N := by
  apply ContinuousLinearMap.opNorm_le_bound _ hN
  intro x
  have hTx : ∀ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) h x) i‖ ≤ ∑ j, ‖h i j‖ * ‖x j‖ := by
    intro i
    have e : (Matrix.toEuclideanCLM (𝕜 := ℂ) h x) i = ∑ j, h i j * x j := by
      change (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) h x)) i = _
      rw [Matrix.ofLp_toEuclideanCLM]
      rfl
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_mul]
  have hsq : ∀ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) h x) i‖ ^ 2 ≤
      N * ∑ j, ‖h i j‖ * ‖x j‖ ^ 2 := by
    intro i
    calc ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) h x) i‖ ^ 2 ≤ (∑ j, ‖h i j‖ * ‖x j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hTx i) 2
      _ ≤ (∑ j, ‖h i j‖) * ∑ j, ‖h i j‖ * ‖x j‖ ^ 2 :=
          Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => norm_nonneg _)
            (fun j _ => by positivity) (fun j _ => le_of_eq (by ring))
      _ ≤ N * ∑ j, ‖h i j‖ * ‖x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => by positivity)
  have key : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h x‖ ^ 2 ≤ (N * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) h x) i‖ ^ 2
        ≤ ∑ i, N * ∑ j, ‖h i j‖ * ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = N * ∑ j, (∑ i, ‖h i j‖) * ‖x j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
      _ ≤ N * ∑ j, N * ‖x j‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hN
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcol j) (by positivity)
      _ = N ^ 2 * ∑ j, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  have h1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h x‖ := norm_nonneg _
  have h2 : 0 ≤ N * ‖x‖ := mul_nonneg hN (norm_nonneg _)
  nlinarith

/-- Counting the modes within distance `r₁` of a mode. -/
private lemma card_near {d : ℕ} (Λ : Finset (Fin d → ℤ)) (i : LatMode Λ) (r₁ : ℝ) (hr : 1 ≤ r₁) :
    ((Finset.univ.filter (fun j : LatMode Λ => modeDist i j < r₁)).card : ℝ) ≤
      2 * 3 ^ d * r₁ ^ d := by
  set M : ℕ := ⌊r₁⌋₊ with hM
  set φ : LatMode Λ → (Fin d → ℤ) × Fin 2 := fun j => (fun k => j.1.1 k - i.1.1 k, j.2) with hφ
  set T : Finset ((Fin d → ℤ) × Fin 2) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) M) ×ˢ Finset.univ with hT
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j : LatMode Λ => modeDist i j < r₁), φ j ∈ T := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [hT, hφ, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
      and_true]
    intro k
    have hk : ((i.1.1 k - j.1.1 k).natAbs : ℝ) < r₁ := by
      refine lt_of_le_of_lt ?_ hj
      unfold modeDist
      exact_mod_cast Finset.single_le_sum (f := fun k => (i.1.1 k - j.1.1 k).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have hle : (i.1.1 k - j.1.1 k).natAbs ≤ M := Nat.le_floor hk.le
    have habs : |j.1.1 k - i.1.1 k| ≤ (M : ℤ) := by
      rw [abs_sub_comm, Int.abs_eq_natAbs]
      exact_mod_cast hle
    constructor <;> linarith [abs_le.mp habs]
  have hinj : Set.InjOn φ (Finset.univ.filter (fun j : LatMode Λ => modeDist i j < r₁)) := by
    intro j _ j' _ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Prod.ext _ h2
    apply Subtype.ext
    funext k
    have := congrFun h1 k
    linarith
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  have hTcard : T.card = (2 * M + 1) ^ d * 2 := by
    rw [hT, Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  rw [hTcard] at hcard
  have hM1 : (M : ℝ) ≤ r₁ := Nat.floor_le (by linarith)
  have h3 : (2 * (M : ℝ) + 1) ≤ 3 * r₁ := by linarith
  calc ((Finset.univ.filter (fun j : LatMode Λ => modeDist i j < r₁)).card : ℝ)
      ≤ (((2 * M + 1) ^ d * 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (2 * (M : ℝ) + 1) ^ d * 2 := by push_cast; ring
    _ ≤ (3 * r₁) ^ d * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) h3 d
    _ = 2 * 3 ^ d * r₁ ^ d := by rw [mul_pow]; ring

theorem solution (d : ℕ) :
    ∃ Cd : ℝ, 0 < Cd ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (h : Matrix (LatMode Λ) (LatMode Λ) ℂ), h.IsHermitian →
      ∀ r₁ : ℝ, 1 ≤ r₁ → (∀ i j, ‖h i j‖ ≤ 1) → (∀ i j, ¬ modeDist i j < r₁ → h i j = 0) →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ ≤ Cd * r₁ ^ d := by
  refine ⟨2 * 3 ^ d, by positivity, ?_⟩
  intro Λ h hh r₁ hr₁ hbound hzero
  have hrow : ∀ i, ∑ j, ‖h i j‖ ≤ 2 * 3 ^ d * r₁ ^ d := by
    intro i
    calc ∑ j, ‖h i j‖ = ∑ j, (if modeDist i j < r₁ then ‖h i j‖ else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          split_ifs with hc
          · rfl
          · rw [hzero i j hc, norm_zero]
      _ ≤ ∑ j, (if modeDist i j < r₁ then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs
          · exact hbound i j
          · exact le_refl 0
      _ = ((Finset.univ.filter (fun j : LatMode Λ => modeDist i j < r₁)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ 2 * 3 ^ d * r₁ ^ d := card_near Λ i r₁ hr₁
  apply schur_test h _ (by positivity) hrow
  intro j
  calc ∑ i, ‖h i j‖ = ∑ i, ‖h j i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hh.apply i j, norm_star]
    _ ≤ 2 * 3 ^ d * r₁ ^ d := hrow j
