-- Prove2me | solution 1 for UpperTheory.Esk.Dat.mk_smulX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:49.679804+00:00
-- url     : https://prove2.me/submissions/5ec608de-cd2d-4261-ba84-537934f9bbad

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.Dat
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
namespace UpperTheory.Esk.Dat
theorem _root_.solution (γ : GL (Fin 2) F) (z : D.Xs) : (γ : PG F) • z = D.act γ z := rfl
end UpperTheory.Esk.Dat
