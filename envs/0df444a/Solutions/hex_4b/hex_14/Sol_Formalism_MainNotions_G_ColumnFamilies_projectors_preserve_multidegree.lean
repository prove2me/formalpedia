-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.projectors_preserve_multidegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:17.558155+00:00
-- url     : https://prove2.me/submissions/af01e725-1758-49c7-a273-d62d8973a04a

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_fd.hex_1a.Thm_Formalism_MainNotions_G_ColumnFamilies_multidegreeProj_glOperatorsEmbedded_comm
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_of_preserve
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
import Theorems.hex_f1.hex_db.Thm_Formalism_MainNotions_G_Joints_polProj_mem
import Theorems.hex_60.hex_42.Thm_Formalism_MainNotions_G_Joints_polProj_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : ProjectorsPreserveMultidegree := by
  intro F _ _ N m k LL S e _ pr sys B a x hx
  have h := sys.comm_of_preserve (polProj F B)
    (fun nu => isoSub_map_of_comm (glOpsE F LL S e) (polProj F B) (fun a b x => multidegreeProj_glOperatorsEmbedded_comm LL S e B a b x) nu) a x
  rw [polProj_of_mem B x hx] at h
  rw [← h]
  exact polProj_mem B _
end Formalism.MainNotions.G.ColumnFamilies
