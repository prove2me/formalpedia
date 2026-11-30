-- Prove2me | solution 1 for LateralTheory.E.LeafTwTensResPf.leafTwTensRes_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:05.236283+00:00
-- url     : https://prove2.me/submissions/5e8f85da-787f-4615-b53a-1095a3018a40

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_85.hex_a7.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairTwistResolutionMul
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Definitions.hex_e3.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensResPf
import Theorems.hex_0d.hex_d5.Thm_LateralTheory_E_LeafTwTensResPf_res_isTwRes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensResPf
namespace LateralTheory.E.LeafTwTensResPf
theorem _root_.solution (h1 : LeafTensTwres) (h2 : LeafResFlat) : LateralTheory.E.LeafTwPairExistsPf.LeafTwTensRes := by
  intro q _ i j T τ hτ
  exact h1 q i j (i + j) rfl (fun _ ζ => resGen i ζ) (fun _ ζ => resGen j ζ) (res_isTwRes q i) (res_isTwRes q j) (h2 q j) τ hτ
end LateralTheory.E.LeafTwTensResPf
