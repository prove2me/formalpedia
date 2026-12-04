-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgFl.stOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:22.448267+00:00
-- url     : https://prove2.me/submissions/6f0fca1f-1570-4a5b-9f37-94aa2e9db7ab

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_99.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OperatorStatement
import Theorems.hex_8b.hex_9c.Thm_GlobalTheory_CompanionTheory_RgFl_exists_op

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFl
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.RgFl
theorem _root_.solution : StOp := by
  intro G X H _ _ _ _ _ _ _ δ ρ hδ hρ _
  choose A hA using fun y ξ : X => exists_op (H := H) hδ hρ y ξ
  exact ⟨A, hA⟩
end GlobalTheory.CompanionTheory.RgFl
