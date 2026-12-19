-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.inverse_substitution_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T16:58:12.121101+00:00
-- url     : https://prove2.me/submissions/aa8f0bc8-74e0-4544-ab62-cd1821b07c62

import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Definitions.hex_fa.hex_35.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SecondCountableTopologyUnits
import Definitions.hex_04.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_InverseSubstitutionHolds
import Theorems.hex_4a.hex_d0.Thm_Formalism_L2_Th1_A_Plus_inv_subst
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_1e.hex_a4.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_MultiplicativeHaarInverse_inv_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
theorem _root_.solution : InvSubst := by
  intro F _ _ v f t
  exact MultiplicativeHaarInverse.inv_subst f t
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
