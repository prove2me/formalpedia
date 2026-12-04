-- Prove2me | solution 1 for UpperTheory.V.Af.Fin.coe_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:23:10.624507+00:00
-- url     : https://prove2.me/submissions/e19db4c0-3b89-49f5-a2a6-cafbb1fd001f

import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a n : ℕ} (e : Fin a ↪ Fin n) (R : Type) [CommRing R]
variable {R}
namespace UpperTheory.V.Af.Fin
theorem _root_.solution (g : GL (Fin a) R) : (emb e g).val = 1 + ext0 e (g.val - 1) := rfl
end UpperTheory.V.Af.Fin
