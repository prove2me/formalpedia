-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.hD_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:34.755513+00:00
-- url     : https://prove2.me/submissions/2f0681fe-5230-4c55-80a5-086bb2f3250c

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_5d.hex_54.Thm_GlobalTheory_CompanionTheory_RgDescendWall_pk_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
variable {Γ K P : Subgroup G} {Γ₁ K₁ : Subgroup G₁} {j : G₁ →* G} {c : G → ℂ}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
theorem solution (hi : Iwa P K) {ρ : K →* (W →L[ℂ] W)} {s : P → G₁} (hs : ∀ p, j (s p) = p)
    {F : G₁ → A →L[ℂ] W} (hF : Equi j ρ F) (x : G₁) (k : K) :
    hD hi ρ s F (j x * k) = (ρ k⁻¹).comp (F x) := by
  have h := pk_spec hi (j x * k)
  ext a
  show ρ (kOf hi (j x * k))⁻¹ (F (s (pOf hi (j x * k))) a) = ρ k⁻¹ (F x a)
  generalize pOf hi (j x * k) = p at h
  generalize kOf hi (j x * k) = k₀ at h
  have h1 : j (s p) = j x * ((k * k₀⁻¹ : K) : G) := by
    rw [hs]
    have : (p : G) = (j x * k) * (k₀ : G)⁻¹ := eq_mul_inv_of_mul_eq h.symm
    rw [this]
    simp [mul_assoc]
  rw [hF x (s p) (k * k₀⁻¹) h1 a, ← ContinuousLinearMap.mul_apply, ← map_mul]
  congr 2
  group
