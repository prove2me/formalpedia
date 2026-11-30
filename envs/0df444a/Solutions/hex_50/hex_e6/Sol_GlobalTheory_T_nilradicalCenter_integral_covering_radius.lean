-- Prove2me | solution 1 for GlobalTheory.T.nilradicalCenter_integral_covering_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:18:42.816288+00:00
-- url     : https://prove2.me/submissions/c2f54b8a-df3d-4f76-8d86-d56336d35f2c

import Mathlib
import Definitions.hex_ea.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilradicalCenterIntegralCoveringRadius
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_6a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilradicalCenterIntegralCoveringRadiusStatement
import Theorems.hex_93.hex_01.Thm_GlobalTheory_Count_CentralCover_main
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Count_PerpStep_main
import Theorems.hex_e4.hex_a1.Thm_GlobalTheory_FiniteSumFlagMeasures_main
import Theorems.hex_ec.hex_ef.Thm_GlobalTheory_IntegralBoundFlagMeasures_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA) (R : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hi rho : ℝ), IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) R → R ≤ perpIn I x R → 0 < hi → largestSize (bas I) (frm I x) R ≤ hi → hi ^ 2 ≤ rho / 4 → ∀ Z ∈ cenReal I R, ∃ Z₀ ∈ cenInt I x R, normAt I x (Z - diagEmb I Z₀) ≤ ((I.n : ℝ) ^ 2 * I.f) * I.rd * rho / (16 * Real.sqrt I.f) := by
  first | exact @GlobalTheory.Count.CentralCover.main | exact GlobalTheory.Count.CentralCover.main | (intros; apply GlobalTheory.Count.CentralCover.main <;> assumption)
end _root_.GlobalTheory.T
