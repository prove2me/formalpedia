-- Prove2me | solution 2 for GlobalTheory.T.image_rationalOrthComplementUnitary_eq_rationalStabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:46.052895+00:00
-- url     : https://prove2.me/submissions/b754c4e1-75f8-4d08-b9c7-edd9998e8c14

import Mathlib
import Definitions.hex_d3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImageRationalOrthComplementUnitaryEqRationalStab
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_bb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImageRationalOrthComplementUnitaryEqRationalStabStatement
import Theorems.hex_8b.hex_65.Thm_GlobalTheory_StabUnfold_image_rational_eq_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (D : Sib I) (s : Bool) (x : Fin I.n → I.E) (A : Matrix (Fin I.n) (Fin D.n) I.E) (xf : I.Gf), IsPerp D s x A xf → ∀ (jv : ∀ v, Formalism.REAL.UJ (D.ε v) →* Formalism.REAL.UJ (I.ε v)) (jf : D.inst.Gf →* I.Gf), IsInfEmb D x A jv → IsFinEmb D x A jf → embA D jv jf '' D.inst.GFset = stabF I x := by
  first | exact @GlobalTheory.StabUnfold.image_rational_eq_stab | exact GlobalTheory.StabUnfold.image_rational_eq_stab | (intros; apply GlobalTheory.StabUnfold.image_rational_eq_stab <;> assumption)
end _root_.GlobalTheory.T
