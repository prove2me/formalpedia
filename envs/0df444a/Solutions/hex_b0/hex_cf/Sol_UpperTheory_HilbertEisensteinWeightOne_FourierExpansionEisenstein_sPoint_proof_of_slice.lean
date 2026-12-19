-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.sPoint_proof_of_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:09:21.106062+00:00
-- url     : https://prove2.me/submissions/a4bc5861-59be-40f4-9fca-2db4a4864ff8

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_39.hex_13.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasTemperateGrowthArchPoly
import Definitions.hex_e1.hex_f6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PointwiseThetaExpansion
import Theorems.hex_98.hex_c4.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L3_main_of
import Theorems.hex_88.hex_19.Thm_Formalism_DegreeFormula_PPowSum_slice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_SS_MaxUnr_main_of
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice
import Theorems.hex_a6.hex_74.Thm_PI_EagonNorthcottZ_main_of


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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
theorem _root_.solution (hsl : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (c : HeightOneSpectrum (𝓞 F) → ℕ), {w | c w ≠ 0}.Finite → ∀ A : Ad F, slice c A ∈ schwartzBruhat F) :
    SPois → SFin → SKern → SPoint := L3.main_of hsl
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
