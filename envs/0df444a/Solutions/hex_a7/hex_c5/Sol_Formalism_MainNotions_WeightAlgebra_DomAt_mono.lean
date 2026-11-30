-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.DomAt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:33:48.76629+00:00
-- url     : https://prove2.me/submissions/b29bb3d6-e1bb-45ec-bc5d-a30335b7c4ef

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.WeightAlgebra
namespace DomAt
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {j nW : ℕ} {CP C2 : ℝ} (h : DomAt D large₂ j nW CP) (hle : CP ≤ C2)
    (hZ : C2 ^ 20 ≤ Zb D large₂) : DomAt D large₂ j nW C2 := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hC2 : 0 ≤ C2 := by linarith
  have hZ0 : 0 ≤ Zb D large₂ := le_trans (pow_nonneg hC2 20) hZ
  refine ⟨by linarith, hZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h3.trans (mul_le_mul_of_nonneg_right hle hZ0)
  · exact h4.trans (mul_le_mul_of_nonneg_right hle hZ0)
  · exact h5.trans (mul_le_mul_of_nonneg_right hle hZ0)
  · exact h6.trans (mul_le_mul_of_nonneg_right hle hZ0)
  · exact h7.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hZ0 2))
  · exact h8.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hZ0 3))
  · exact h9.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hZ0 4))
  · exact h10.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hZ0 10))
end DomAt
end Formalism.MainNotions.WeightAlgebra
