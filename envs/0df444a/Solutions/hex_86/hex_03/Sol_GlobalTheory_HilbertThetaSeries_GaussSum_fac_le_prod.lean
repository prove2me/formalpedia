-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.GaussSum.fac_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T17:03:51.05966+00:00
-- url     : https://prove2.me/submissions/68333c60-5a31-4925-aa0f-d29804e04f95

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_d7.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPosGramQuadFormTotallyPositiveProperness
import Definitions.hex_a7.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_GaussSumBound
import Theorems.hex_7c.hex_35.Thm_GlobalTheory_HilbertThetaSeries_GaussSum_one_le_fac
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_b1.hex_a1.Thm_GlobalTheory_TwistDet_IsSub_erase
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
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
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.GaussSum
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace GlobalTheory.HilbertThetaSeries.GaussSum
theorem _root_.solution (z : Hn F) (v : InfinitePlace F) :
    (1 + ‖(z v : ℂ)‖ ^ 2) / (z v).im ≤ ∏ w, (1 + ‖(z w : ℂ)‖ ^ 2) / (z w).im := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  have h1 : 1 ≤ ∏ w ∈ Finset.univ.erase v, (1 + ‖(z w : ℂ)‖ ^ 2) / (z w).im :=
    Finset.prod_induction _ (fun t : ℝ => 1 ≤ t) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun w _ => one_le_fac (z w)
  have h0 : 0 ≤ (1 + ‖(z v : ℂ)‖ ^ 2) / (z v).im := le_trans zero_le_one (one_le_fac (z v))
  nlinarith
end GlobalTheory.HilbertThetaSeries.GaussSum
