-- Prove2me | solution 1 for UpperTheory.Esk.dGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T19:22:34.693552+00:00
-- url     : https://prove2.me/submissions/c46f7b07-456e-4dff-9e18-3526a1a11736

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_94.hex_e0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_DGoodP
import Theorems.hex_b3.hex_00.Thm_UpperTheory_Esk_GoodOperatorConjugation_good_of
import Theorems.hex_9a.hex_93.Thm_UpperTheory_Esk_GoodOperatorConjugation_reg_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d6.hex_36.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_good_of
import Theorems.hex_a7.hex_a2.Thm_Formalism_FourierDecayAlt_P_Mx7_good_of
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_4b.hex_50.Thm_Formalism_FourierDecayAlt_P_Qx6_good_of
import Theorems.hex_5f.hex_e0.Thm_Formalism_MainNotions_BigCellDensity_good_of
import Theorems.hex_45.hex_b6.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_good_of
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk
namespace UpperTheory.Esk
theorem _root_.solution : AMem → DGood := by
  intro _ F _ _ _ c ω χ hχ W n a ha
  exact ⟨GoodOperatorConjugation.good_of hχ ha, fun ⟨w, hw, hc⟩ => GoodOperatorConjugation.reg_of hχ ha hw hc⟩
end UpperTheory.Esk
