-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L1.mem_dual_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:31:02.80353+00:00
-- url     : https://prove2.me/submissions/c5e4fbcd-c2cf-41e4-86d1-f3e391d41bcb

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_21.hex_25.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierInfinite
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_39.hex_13.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasTemperateGrowthArchPoly
import Theorems.hex_ee.hex_59.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L1_count_levelIdeal
import Theorems.hex_26.hex_3a.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L1_count_different
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d4.hex_de.Thm_GroundTheory_Global_count_traceDualIdeal
import Theorems.hex_1e.hex_fc.Thm_GroundTheory_Global_mem_idealFiniteAdeles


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
open scoped Matrix nonZeroDivisors
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L1
open NumberField.mixedEmbedding NumberField.InfinitePlace Function
open scoped SchwartzMap FourierTransform Real Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L1
theorem _root_.solution {c : HeightOneSpectrum (𝓞 F) → ℕ} (hc : {w | c w ≠ 0}.Finite) (Z : Af F) :
    Z ∈ idealFiniteAdeles (traceDualIdeal F (levelIdeal c)) ↔
      ∀ w, Valued.v (pLoc F w Z) ≤ WithZero.exp ((c w : ℤ) + dd w) := by
  rw [mem_idealFiniteAdeles]
  refine forall_congr' fun w => ?_
  rw [count_traceDualIdeal, count_levelIdeal hc, count_different, neg_neg]
  rfl
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L1
