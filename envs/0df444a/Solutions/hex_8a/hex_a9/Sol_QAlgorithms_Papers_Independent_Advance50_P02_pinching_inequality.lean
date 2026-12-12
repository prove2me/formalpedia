-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P02.pinching_inequality
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:10:39.249459+00:00
-- url     : https://prove2.me/submissions/f913a466-627f-4291-a8ae-ce193f7d4436

import Definitions.hex_93.hex_da.Def_QAlgorithms_Papers_Independent_Advance50_P02

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open QAlgorithms.Papers.Independent.Advance50.P02 (distinctCount distinctEigenvalueSet)
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P06 (Below)
open QAlgorithms.Papers.Independent.Dependency50.P28 (pinch)

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem spectralProjections_sum (sigma : Mat I) (h : sigma.IsHermitian) :
    (∑ l ∈ Finset.univ.image h.eigenvalues,
      cfc (fun x : ℝ => if x = l then 1 else 0) sigma) = 1 := by
  classical
  let eigenvalues := Finset.univ.image h.eigenvalues
  let indicator (l x : ℝ) : ℝ := if x = l then 1 else 0
  have finiteSpectrum : (spectrum ℝ sigma).Finite := by
    rw [h.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  change (∑ l ∈ eigenvalues, cfc (indicator l) sigma) = 1
  rw [← cfc_sum indicator sigma eigenvalues (fun l _ => finiteSpectrum.continuousOn _),
    ← cfc_const_one (R := ℝ) sigma h.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  rw [h.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hi : h.eigenvalues i ∈ eigenvalues := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem (h.eigenvalues i) hi]
  · simp [indicator]
  · intro l _ hne
    simp [indicator, Ne.symm hne]

/-- The sum of pairwise squared differences gives the finite Cauchy–Schwarz bound. -/
private theorem posSemidef_card_smul_sum_sub {α : Type} (s : Finset α)
    (rho : Mat I) (hrho : rho.PosSemidef) (P : α → Mat I)
    (hP : ∀ a, (P a).IsHermitian) (hsum : ∑ a ∈ s, P a = 1) :
    ((s.card : ℂ) • (∑ a ∈ s, P a * rho * P a) - rho).PosSemidef := by
  have hpos : (∑ a ∈ s, ∑ b ∈ s, (P a - P b)ᴴ * rho * (P a - P b)).PosSemidef :=
    Matrix.posSemidef_sum s fun a _ => Matrix.posSemidef_sum s fun b _ =>
      hrho.conjTranspose_mul_mul_same (P a - P b)
  let D (a b : α) : Mat I := P a * rho * P a - P a * rho * P b
  have hterm (a b : α) :
      (P a - P b)ᴴ * rho * (P a - P b) = D a b + D b a := by
    rw [Matrix.conjTranspose_sub, (hP a).eq, (hP b).eq]
    dsimp [D]
    noncomm_ring
  have hsumD : (∑ a ∈ s, ∑ b ∈ s, D a b) =
      (s.card : ℂ) • (∑ a ∈ s, P a * rho * P a) - rho := by
    simp only [D, Finset.sum_sub_distrib, Finset.sum_const]
    rw [Finset.sum_nsmul]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, ← Finset.mul_sum, hsum, mul_one, ← Finset.sum_mul,
      one_mul]
  have hidentity :
      (∑ a ∈ s, ∑ b ∈ s, (P a - P b)ᴴ * rho * (P a - P b)) =
        (2 : ℂ) • ((s.card : ℂ) • (∑ a ∈ s, P a * rho * P a) - rho) := by
    simp only [hterm, Finset.sum_add_distrib]
    conv_lhs => enter [2]; rw [Finset.sum_comm]
    rw [hsumD, two_smul]
  rw [hidentity] at hpos
  have hhalf : (0 : ℂ) ≤ 2⁻¹ := by norm_num [Complex.le_def]
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using
    hpos.smul hhalf

theorem solution (rho sigma : Mat I) (hrho : rho.PosSemidef) (hsigma : sigma.PosSemidef) :
    Below rho ((distinctCount sigma : ℂ) • pinch sigma rho) := by
  classical
  have h : sigma.IsHermitian := hsigma.isHermitian
  rw [Below, distinctCount, distinctEigenvalueSet, pinch, dif_pos h, dif_pos h]
  exact posSemidef_card_smul_sum_sub _ rho hrho _
    (fun l => (cfc_predicate (p := IsSelfAdjoint) (fun x : ℝ => if x = l then 1 else 0)
      sigma).isHermitian) (spectralProjections_sum sigma h)
