-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.gram_flag_family_of_det_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:27:43.825131+00:00
-- url     : https://prove2.me/submissions/00f7303e-599f-48c1-9928-33af646488a2

import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Definitions.hex_a3.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfDetProduct
import Theorems.hex_62.hex_a2.Thm_Formalism_MainNotions_GramProductBounds_id_of_detUU
import Theorems.hex_00.hex_be.Thm_Formalism_MainNotions_GramProductBounds_gram_flag_family_of_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution (h : DetProductFormula) {eps : ℝ} (Fm : FamP eps) (Cg cb Cu cT CT C0 A : ℝ) :
    FamilyGenericTermDetProductBound Fm Cg cb Cu cT CT C0 A :=
  gram_flag_family_of_identity (id_of_detUU h) Fm Cg cb Cu cT CT C0 A
end Formalism.MainNotions.GramProductBounds
