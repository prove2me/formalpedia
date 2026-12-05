-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.conv_desc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:49.985468+00:00
-- url     : https://prove2.me/submissions/6a271ebe-ede1-45bc-8d5f-607d06853862

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_03.hex_31.Thm_GlobalTheory_CompanionTheory_RgDescendWall_cos_exists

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
theorem solution (hΓ : Γ₁.map j = Γ) (hsurj : ∀ g, ∃ (x : G₁) (k : K), g = j x * k) {l : G → ℝ}
    {l₁ : G₁ → ℝ} (hl₁ : ∀ x, l₁ x = l (j x)) (hinv : ∀ γ ∈ Γ, γ ∈ P → ∀ x, l (γ * x) = l x)
    (hr : ∀ g, ∀ k ∈ K, l (g * k) = l g) (hc : Conv Γ₁ (P.comap j) l₁) : Conv Γ P l := by
  obtain ⟨φ, hφ⟩ := cos_exists (P := P) hΓ
  intro g
  obtain ⟨x, k, rfl⟩ := hsurj g
  have h1 := hc x
  rw [← φ.summable_iff]
  refine h1.congr (fun q => ?_)
  obtain ⟨γ, hγ, hγP, h⟩ := hφ q
  simp only [Function.comp]
  rw [hl₁, map_mul, h, mul_assoc, hinv γ hγ hγP, ← mul_assoc, hr _ _ k.2]
