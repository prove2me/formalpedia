-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.descend2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:28:57.714522+00:00
-- url     : https://prove2.me/submissions/35d5d79b-0ea7-4641-ac38-06c013c2c236

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_f5.hex_80.Thm_GlobalTheory_CompanionTheory_RgDescendWall_isPar_comap
import Theorems.hex_0d.hex_ce.Thm_GlobalTheory_CompanionTheory_RgDescendWall_kj_cont
import Theorems.hex_67.hex_6b.Thm_GlobalTheory_CompanionTheory_RgDescendWall_secSp_eq
import Theorems.hex_a4.hex_41.Thm_GlobalTheory_CompanionTheory_RgDescendWall_wall_desc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution : SecLaw → Descend2 := by
  intro hSec G _ _ _ _ _ W _ _ _ K ρ hK hρ G₁ _ _ _ _ _ j Γ P Γ₁ K₁ c η η' β s hj hK₁ hKK hΓ hsc hjs hsK
    hi₁ hpar hη hη' hβ hW
  have hcont : Continuous (ρ.comp (kj j hKK)) := hρ.comp (kj_cont hj hKK)
  have hpar₁ := isPar_comap hj hΓ hi₁ hpar
  have law : Law K P c ρ := (hSec G W K ρ hK hρ Γ P c hpar).1
  have law₁ : Law K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j hKK)) :=
    (hSec G₁ W K₁ _ hK₁ hcont Γ₁ _ _ hpar₁).1
  obtain ⟨R, D, Op, H₁, hw⟩ := hW W (ρ.comp (kj j hKK)) hcont
  exact ⟨R, D, _, _, wall_desc hK hρ hKK hΓ hsc hjs hi₁ hpar hη hη' hβ law law₁
    (secSp_eq hKK hjs hsK ρ).symm hw⟩
