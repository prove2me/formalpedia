-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.sec_right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:28:05.04748+00:00
-- url     : https://prove2.me/submissions/3320b66a-65a2-4f82-83b9-5880227d35de

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap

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
theorem solution (hi : Iwa P K) {ρ : K →* (W →L[ℂ] W)} (law : Law K P c ρ) {w : W}
    (hw : w ∈ secSp K P c ρ) (g : G) (k : K) :
    sec K P c ρ (g * k) w = ρ k⁻¹ (sec K P c ρ g w) := by
  obtain ⟨p, hp, k₀, hk₀, rfl⟩ := hi g
  have h1 := law w hw p hp (⟨k₀, hk₀⟩ * k)
  have h2 := law w hw p hp ⟨k₀, hk₀⟩
  simp only [Subgroup.coe_mul] at h1 h2
  rw [mul_assoc, h1, h2, map_smul, mul_inv_rev, map_mul]
  rfl
