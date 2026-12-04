-- Prove2me | solution 1 for GlobalTheory.ExtCharCont.continuousAt_detRoot_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:22:41.879271+00:00
-- url     : https://prove2.me/submissions/88daa4d5-83c7-463f-85da-8a8a9e860714

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharCont
open GlobalTheory.ExtChar Polynomial
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.ExtCharCont
theorem _root_.solution : ContinuousAt (detRoot ε) 1 := by
  have h1 : Continuous fun g : UJ ε => (umat g).det :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_det
  have h2 : (umat (1 : UJ ε)).det ∈ Complex.slitPlane := by
    have : umat (1 : UJ ε) = 1 := rfl
    rw [this, Matrix.det_one]
    exact Complex.one_mem_slitPlane
  have h3 : ContinuousAt (fun g : UJ ε => Complex.arg (umat g).det) 1 :=
    ContinuousAt.comp (f := fun g : UJ ε => (umat g).det) (Complex.continuousAt_arg h2) h1.continuousAt
  exact Circle.exp.continuous.continuousAt.comp (h3.div_const _)
end GlobalTheory.ExtCharCont
