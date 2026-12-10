-- Prove2me | solution 1 for GlobalTheory.T.harrisTaylor_tensor_order_algEquiv_matrix_charP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:18:35.346547+00:00
-- url     : https://prove2.me/submissions/39d4c7f5-f405-43de-86fd-1d21a9b05e64

import Mathlib
import Definitions.hex_c9.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharP
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharPStatement
import Theorems.hex_53.hex_8a.Thm_GlobalTheory_UPel_HT_Datum_charP_tensor_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (k : Type) [Field k] [CharP k p] [Algebra (𝓞 D.F) k], Nonempty ((k ⊗[𝓞 D.F] D.O) ≃ₐ[k] Matrix (Fin D.m) (Fin D.m) k) := by
  first | (exact @GlobalTheory.UPel.HT.Datum.charP_tensor_matrix) | (exact GlobalTheory.UPel.HT.Datum.charP_tensor_matrix) | (intros; apply GlobalTheory.UPel.HT.Datum.charP_tensor_matrix  <;> assumption)
end _root_.GlobalTheory.T
