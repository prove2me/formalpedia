-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.SLowLib.thetaS_eq_Srow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T19:25:53.419508+00:00
-- url     : https://prove2.me/submissions/7447d67e-0943-4aa4-99f5-7c33c21a858a

import Definitions.hex_36.hex_76.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContDiffOnOfContDiffAtOne
import Definitions.hex_9e.hex_b5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibSmoothDec
import Definitions.hex_37.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_FiniteSupportOfHyp
import Definitions.hex_37.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ChartEisIntDifferentiableAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_bc.hex_1f.Thm_Formalism_MainNotions_Pk_EvD_toL
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_f4.hex_9d.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_integral_count_Xi
import Theorems.hex_fb.hex_63.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_row_term
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap ContDiff Topology
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
set_option linter.unusedSectionVars false
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.SLowLib
open UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.SLowLib
theorem _root_.solution (c : HeightOneSpectrum (𝓞 F) → ℕ) (g : GA F 2) (a : Ideles F)
    (y : GL (Fin 2) (UpperTheory.V.TR.Rinf F)) :
    thetaS (Phi c) (Matrix.GeneralLinearGroup.scalar (Fin 2) a * g * UpperTheory.V.TR.infGL F 2 y) =
      Srow c g a (UpperTheory.V.TR.toL y.val) := by
  unfold thetaS Srow
  rw [integral_count_Xi]
  refine tsum_congr fun ξ => ?_
  rw [mul_assoc, row_term, mul_comm]
end UpperTheory.HilbertEisensteinWeightOne.SLowLib
