-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.map_mem_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:05:53.485972+00:00
-- url     : https://prove2.me/submissions/62cc2882-713a-4891-ba02-16be5ab3568f

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
variable {κ κ' : Type} [CommRing κ] [CommRing κ'] {r : ℕ}
namespace GlobalTheory.GoodLatCompare
theorem _root_.solution (i : κ ≃+* κ') (g : GL (Fin r) κ) :
    Matrix.GeneralLinearGroup.map (i : κ →+* κ') g ∈ unip κ' r ↔ g ∈ unip κ r := by
  refine and_congr (forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => ?_)
    (forall_congr' fun a => ?_)
  · exact map_eq_zero_iff i i.injective
  · exact map_eq_one_iff i i.injective
end GlobalTheory.GoodLatCompare
