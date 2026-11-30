-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.adm_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:09:07.639506+00:00
-- url     : https://prove2.me/submissions/0f237ab3-d954-4685-89bb-2800164a9fed

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_3e.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmFourteen
import Theorems.hex_0d.hex_8a.Thm_Formalism_MainNotions_G_ColumnFamilies_isotypic_projections_commute_holds
import Theorems.hex_c7.hex_f5.Thm_Formalism_MainNotions_G_ColumnFamilies_joint_components_paths_of_joint_dimension
import Theorems.hex_ef.hex_9c.Thm_Formalism_MainNotions_G_ColumnFamilies_lower_set_types_span
import Theorems.hex_41.hex_0f.Thm_Formalism_MainNotions_G_ColumnFamilies_restJointDim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.JointComponentsPaths D :=
  joint_components_paths_of_joint_dimension D (isotypic_projections_commute_holds D) (lower_set_types_span D) restJointDim
end Formalism.MainNotions.G.ColumnFamilies
