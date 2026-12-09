-- Prove2me | solution 1 for GlobalTheory.HCF.Equi.absDetA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:09.788929+00:00
-- url     : https://prove2.me/submissions/d8c80e1b-156e-456c-aa58-165987090a62

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_e8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGLStatement
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenformsStatement
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_61.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFormsEquicontinuousOnBand
import Theorems.hex_75.hex_2b.Thm_GroundTheory_Automorphic_Reduction_adeleAbs_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology Pointwise
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Equi
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.HCF.Equi
theorem _root_.solution (g : GA E a) :
    absDetA g = (GroundTheory.Global.IdeleGroup.ideleModule E (Matrix.GeneralLinearGroup.det g) : ℝ) := by
  unfold absDetA
  exact GroundTheory.Automorphic.Reduction.adeleAbs_units (K := E) _
end GlobalTheory.HCF.Equi
