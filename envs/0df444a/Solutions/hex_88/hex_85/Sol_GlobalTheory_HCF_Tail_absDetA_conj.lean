-- Prove2me | solution 1 for GlobalTheory.HCF.Tail.absDetA_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:08:36.628486+00:00
-- url     : https://prove2.me/submissions/f42d8fef-f703-44e0-bcd7-04e13de9f7a4

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFormsEquicontinuousOnBandStatement
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactDetBandSiegelSetStatement
import Definitions.hex_7c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroupStatement
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjArchUnipotentMemNhdsOneStatement
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfOscillationScaledUnipFDStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsUniformlySmallOutsideCompactBand
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_HCF_Tail_absDetA_mul
import Theorems.hex_70.hex_b5.Thm_GlobalTheory_HCF_Equi_absDetA_mul
import Theorems.hex_d6.hex_f8.Thm_GlobalTheory_HCF_absDetA_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Tail
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.HCF.Tail
theorem _root_.solution (x u : GA E a) (hu : absDetA u = 1) : absDetA (x * (x⁻¹ * u * x)) = absDetA x := by
  have h1 : absDetA x⁻¹ * absDetA x = 1 := by rw [← absDetA_mul, inv_mul_cancel, absDetA_one]
  rw [absDetA_mul, absDetA_mul, absDetA_mul, hu, mul_one, h1, mul_one]
end GlobalTheory.HCF.Tail
