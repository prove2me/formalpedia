-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.IsWhitTest.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:01:36.448584+00:00
-- url     : https://prove2.me/submissions/752e3a01-001c-43ce-824b-e272c487b37d

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_b9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankinSelbergTestFunction
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_c1.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_BlockTriangularLevi
import Definitions.hex_ef.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGlue
import Theorems.hex_a6.hex_7a.Thm_UpperTheory_Reformulated_B_P6_BlockTriangularLevi_DiscreteGroups_sglob_LConv_IsWhitTest_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace DiscreteGroups.sglob.LConv
namespace IsWhitTest
theorem _root_.solution {m : ℕ} {ψ : AddChar k Circle} {f f' : GL (Fin m) k → ℂ} (h : IsWhitTest ψ f)
    (h' : IsWhitTest ψ f') : IsWhitTest ψ fun g => f g - f' g :=
  _root_.UpperTheory.Reformulated.B.P6.BlockTriangularLevi.DiscreteGroups.sglob.LConv.IsWhitTest.sub h h'
end IsWhitTest
end DiscreteGroups.sglob.LConv
