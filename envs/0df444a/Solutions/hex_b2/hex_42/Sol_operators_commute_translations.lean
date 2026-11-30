-- Prove2me | solution 1 for operators_commute_translations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:15:22.002429+00:00
-- url     : https://prove2.me/submissions/d0de6138-59b1-4dd8-b394-d66c2445781c

import Definitions.hex_6f.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_OperatorsCommuteTranslationsOfLeftRight
import Definitions.hex_89.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_OfFnProdIntertwine
import Definitions.hex_6e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_LyQminorLeft
import Definitions.hex_63.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_OperatorModel
import Definitions.hex_25.hex_0b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AAInvTrans
import Theorems.hex_8b.hex_bb.Thm_AAInvW_algebra_aa
import Theorems.hex_9e.hex_f6.Thm_AAInvW_algebra_aa_vector
import Theorems.hex_cd.hex_b1.Thm_AAInvW_hpk_involution
import Theorems.hex_f8.hex_88.Thm_AAInvW_left_aa
import Theorems.hex_4a.hex_f6.Thm_AAInvW_operator_model
import Theorems.hex_5b.hex_b4.Thm_AAInvW_operators_commute_translations_of_left_right
import Theorems.hex_06.hex_13.Thm_AAInvW_rightAA_of
import Theorems.hex_ba.hex_95.Thm_AAInvW_subset_inverse_column
import Theorems.hex_48.hex_cf.Thm_AAInvW_subset_row_star
import Theorems.hex_4c.hex_ca.Thm_AAInvW_subset_upper_hessenberg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.C3.OperatorsCommuteTranslations :=
  AAInvW.operators_commute_translations_of_left_right AAInvW.left_aa
    (AAInvW.rightAA_of AAInvW.operator_model AAInvW.algebra_aa AAInvW.algebra_aa_vector AAInvW.hpk_involution
      AAInvW.subset_upper_hessenberg AAInvW.subset_inverse_column AAInvW.subset_row_star)
    AAInvW.subset_upper_hessenberg
