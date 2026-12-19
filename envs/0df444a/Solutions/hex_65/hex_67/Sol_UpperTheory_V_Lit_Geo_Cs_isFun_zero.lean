-- Prove2me | solution 1 for UpperTheory.V.Lit.Geo.Cs.isFun_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:07:57.765834+00:00
-- url     : https://prove2.me/submissions/c059ebb8-25b1-4c62-937a-59d48deaff5a

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsDefs
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open scoped TensorProduct ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Geo.Cs
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Dr.Geo Γ V S d)
namespace UpperTheory.V.Lit.Geo.Cs
theorem _root_.solution : IsFun G 0 := ⟨fun _ => contDiffOn_const, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
end UpperTheory.V.Lit.Geo.Cs
