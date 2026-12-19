-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.inv_mul_rpow_half_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T16:06:33.91309+00:00
-- url     : https://prove2.me/submissions/066d0675-d71c-42d8-b4e7-879f9be25788

import Definitions.hex_f4.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinGrowth
import Definitions.hex_a8.hex_1b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SGrowth
import Theorems.hex_f8.hex_fb.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinGrowth_rpow_half_le
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_2f.hex_a0.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_inv_pos
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
theorem _root_.solution (x : ℝ) (hx : 0 < x) : x⁻¹ * x ^ ((1 : ℝ) / 2) ≤ 1 + x⁻¹ := by
  have h1 : x⁻¹ * x ^ ((1 : ℝ) / 2) = x⁻¹ ^ ((1 : ℝ) / 2) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg_one x, ← Real.rpow_add hx, ← Real.rpow_neg hx.le]
    norm_num
  rw [h1]
  exact rpow_half_le _ (inv_pos.2 hx)
end UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
