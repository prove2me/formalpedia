-- Prove2me | solution 1 for PI.AprimeInfW.orbM_sect_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:18.007572+00:00
-- url     : https://prove2.me/submissions/920ce7fc-ba96-491b-ae23-b48a374d1634

import Mathlib
import Definitions.hex_0b.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HaarUniqInf
import Definitions.hex_35.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbMSectMul
import Theorems.hex_74.hex_88.Thm_PI_AprimeInfW_mem_H_iff
import Theorems.hex_e2.hex_92.Thm_PI_AprimeInfW_sect_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)
namespace PI.AprimeInfW
theorem _root_.solution (y : TupI X) (hy : ∃ g : GI X, orbM X u' g = y)
    (h : Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u')) :
    orbM X u' (sect X u' y * (h : GI X)) = y := by
  have e1 := sect_spec X u' y hy
  unfold orbM at e1 ⊢
  rw [mul_smul, (mem_H_iff X u' h).1 h.2, e1]
end PI.AprimeInfW
