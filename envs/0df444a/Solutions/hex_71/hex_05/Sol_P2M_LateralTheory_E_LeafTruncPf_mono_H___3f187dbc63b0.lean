-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafTruncPf_mono_H___3f187dbc63b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:40.674611+00:00
-- url     : https://prove2.me/submissions/03de38ef-7820-438d-a933-6b9176929fec

import Definitions.hex_3e.hex_3b.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostRelCut
import Definitions.hex_ff.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_LeafTruncPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Pretriangulated Triangulated
open LateralTheory LateralTheory.E LateralTheory.E.LeafTruncPf
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
namespace LateralTheory.E.LeafTruncPf
theorem _root_.solution (Y : DerivedCategory C) (n : ℤ) :
    Mono ((DerivedCategory.homologyFunctor C n).map
      ((DerivedCategory.TStructure.t.truncLTι (n + 1)).app Y)) := by
  have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished (n + 1) Y
  have := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n (by lia)).2
    (IsZero.eq_of_src (DerivedCategory.isZero_of_isGE _ (n + 1) (n - 1) (by lia)) _ _)
  exact this
end LateralTheory.E.LeafTruncPf
