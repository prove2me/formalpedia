-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.sf_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:31.792485+00:00
-- url     : https://prove2.me/submissions/0446c1e8-bf64-4826-82e6-ba1c6875c248

import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Theorems.hex_ff.hex_68.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_all_first_form
import Theorems.hex_11.hex_28.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_all_forms_holds
import Theorems.hex_79.hex_4c.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_all_second_form
import Theorems.hex_c5.hex_dd.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_all_weight_form
import Theorems.hex_8c.hex_75.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_basic_form
import Theorems.hex_ff.hex_0c.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_second_form
import Theorems.hex_fe.hex_36.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_weight_form
import Theorems.hex_b2.hex_83.Thm_Formalism_RepresentationBoundsCohomology_SF_split_all_second_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : AllSplitF ∧ SplitAllF ∧ StatRealF ∧ StatReal2F ∧ StatRealWAF ∧ StatRealAll1F ∧ StatRealAll2F ∧
    StatRealAllWAF :=
  ⟨realization_all_forms_holds, split_all_second_form, realization_basic_form, realization_second_form, realization_weight_form, realization_all_first_form, realization_all_second_form, realization_all_weight_form⟩
end Formalism.RepresentationBoundsCohomology.SF
