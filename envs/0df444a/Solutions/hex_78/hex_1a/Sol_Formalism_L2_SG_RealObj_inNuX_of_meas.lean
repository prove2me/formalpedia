-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.inNuX_of_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:33:44.685147+00:00
-- url     : https://prove2.me/submissions/b5623083-6351-439c-813c-2db721cc54a8

import Mathlib
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Theorems.hex_40.hex_3b.Thm_Formalism_L2_SG_RealObj_hilbert_schmidt_nonneg_alt
import Theorems.hex_d3.hex_b0.Thm_Formalism_L2_SG_RealObj_cooOf_nonneg
import Theorems.hex_bb.hex_b7.Thm_Formalism_CorankShareLayerCake_FR_Pgsn2pfrla_hilbert_schmidt_nonneg_alt
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj
theorem _root_.solution (u u' : D.what₂.Word) (sc : ℝ) (hm : Measurable (wt X u u')) : InNuX X u u' sc := by
  have hC := cooOf_nonneg X u u' sc
  have hf : Measurable (fun c => ENNReal.ofReal (DisintegrationConstant X u u' sc * wt X u u' c)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hm)
  have key : ∀ c, ENNReal.ofReal (DisintegrationConstant X u u' sc * wt X u u' c) * ENNReal.ofReal (hilbertSchmidtSqGram X u u' sc c) =
      ENNReal.ofReal (DisintegrationConstant X u u' sc) * ENNReal.ofReal (wt X u u' c * hilbertSchmidtSqGram X u u' sc c) := by
    intro c
    have ho : 0 ≤ hilbertSchmidtSqGram X u u' sc c := hilbert_schmidt_nonneg_alt _
    rcases le_total 0 (wt X u u' c) with hw | hw
    · rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hw, mul_assoc]
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hC hw),
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hw ho), zero_mul, mul_zero]
  unfold InNuX intOOe intCe nuM
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hf
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext c
  exact key c
end Formalism.L2.SG.RealObj
