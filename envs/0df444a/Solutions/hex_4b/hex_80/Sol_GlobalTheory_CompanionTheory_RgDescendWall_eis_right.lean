-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.eis_right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:22.23918+00:00
-- url     : https://prove2.me/submissions/65e330c1-8403-4dca-8915-e29c24eaa088

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_75.hex_56.Thm_GlobalTheory_CompanionTheory_RgDescendWall_sec_right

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
    (hw : w ∈ secSp K P c ρ) {Λ : G → ℂ} (hr : ∀ g, ∀ k ∈ K, Λ (g * k) = Λ g) (g : G) (k : K) :
    eis Γ K P c ρ Λ (g * k) w = ρ k⁻¹ (eis Γ K P c ρ Λ g w) := by
  unfold eis
  have h : rhoE ρ k⁻¹ (∑' q : Cos P Γ, Complex.exp (Λ (rep q * g)) • sec K P c ρ (rep q * g) w) =
      ∑' q : Cos P Γ, rhoE ρ k⁻¹ (Complex.exp (Λ (rep q * g)) • sec K P c ρ (rep q * g) w) :=
    (rhoE ρ k⁻¹).map_tsum
  refine Eq.trans ?_ h.symm
  refine tsum_congr fun q => ?_
  rw [← mul_assoc, hr _ _ k.2, sec_right hi law hw, map_smul]
  rfl
