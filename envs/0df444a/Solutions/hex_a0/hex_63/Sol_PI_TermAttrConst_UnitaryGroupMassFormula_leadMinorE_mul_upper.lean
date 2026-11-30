-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.leadMinorE_mul_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:39:03.368174+00:00
-- url     : https://prove2.me/submissions/30d52c66-9474-486a-8076-52806498fd86

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Theorems.hex_bf.hex_f1.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_sub_mul_upper
import Theorems.hex_33.hex_e4.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_det_upper_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {N : ℕ} (Z B : Matrix (Fin N) (Fin N) E) (hB : IsUpUni B) (l : ℕ) :
    leadMinorE (Z * B) l = leadMinorE Z l := by
  unfold leadMinorE
  split_ifs with h
  · rw [sub_mul_upper h Z B (fun c b hbc => (hB c b).1 hbc), Matrix.det_mul,
      det_upper_one (B.submatrix (Fin.castLE h) (Fin.castLE h)) (fun c b hbc => (hB _ _).1 hbc)
        (fun a => (hB _ _).2 rfl), mul_one]
  · rfl
end PI.TermAttrConst.UnitaryGroupMassFormula
