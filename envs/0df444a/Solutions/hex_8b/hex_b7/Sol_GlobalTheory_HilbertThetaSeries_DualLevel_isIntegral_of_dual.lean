-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.DualLevel.isIntegral_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T16:06:32.557081+00:00
-- url     : https://prove2.me/submissions/3b6bf04b-a1ba-44d7-bb60-38386f86a669

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_8f.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramFormIntegralLatticeProperties
import Definitions.hex_ef.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_DualLatticeIndexEqDiscrPowMulDetPow
import Theorems.hex_91.hex_2a.Thm_GlobalTheory_HilbertThetaSeries_DualLevel_mem_intG
import Theorems.hex_2e.hex_30.Thm_GlobalTheory_HilbertThetaSeries_DualLevel_intG_eq_closure
import Theorems.hex_27.hex_bf.Thm_GlobalTheory_HilbertThetaSeries_DualLevel_trD_eq_closure
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_7e.hex_97.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_traceDual
import Theorems.hex_29.hex_e9.Thm_Formalism_InvariantFactorPaths_G7_Top_traceDual
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_64.hex_79.Thm_GlobalTheory_Mem_R3_DatApi_sum_mem
import Theorems.hex_fe.hex_77.Thm_GlobalTheory_NormSum_mem_intG
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DualLevel
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.DualLevel
theorem _root_.solution {b : F} (h : ∀ x ∈ trD F, ∃ n : ℤ, Algebra.trace ℚ F (x * b) = n) :
    IsIntegral ℤ b := by
  classical
  rw [← mem_intG, intG_eq_closure, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
  rw [← (integralBasis F).sum_repr b]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨n, hn⟩ := h ((integralBasis F).traceDual i) (by
    rw [trD_eq_closure]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩)
  have hc : (integralBasis F).repr b i = n := by
    conv_lhs => rw [← (integralBasis F).traceDual_traceDual]
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm, hn]
  rw [hc, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ n (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.HilbertThetaSeries.DualLevel
