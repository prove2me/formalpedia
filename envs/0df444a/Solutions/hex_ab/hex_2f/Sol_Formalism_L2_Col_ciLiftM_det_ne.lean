-- Prove2me | solution 1 for Formalism.L2.Col.ciLiftM_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:35:33.672627+00:00
-- url     : https://prove2.me/submissions/324368c3-6a82-450b-8c6c-b4dd1395b5b7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_f5.hex_41.Thm_Formalism_L2_Col_ciLiftO_det_notMem
import Theorems.hex_3c.hex_79.Thm_Formalism_L2_Col_ciLiftM_det
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (M : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) : (ciLiftM P M.1).det ≠ 0 := by
  have hinj : Function.Injective (algebraMap (𝓞 E) E) := by
    first
    | exact FaithfulSMul.algebraMap_injective (𝓞 E) E
    | exact NoZeroSMulDivisors.algebraMap_injective (𝓞 E) E
    | exact RingOfIntegers.coe_injective
  rw [ciLiftM_det]
  intro h
  apply ciLiftO_det_notMem M
  rw [(map_eq_zero_iff _ hinj).mp h]
  exact Ideal.zero_mem _
end Formalism.L2.Col
