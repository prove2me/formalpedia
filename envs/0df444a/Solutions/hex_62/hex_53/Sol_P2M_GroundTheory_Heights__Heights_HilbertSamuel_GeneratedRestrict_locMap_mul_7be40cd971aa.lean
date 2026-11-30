-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mul_7be40cd971aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:40:20.600121+00:00
-- url     : https://prove2.me/submissions/b81fb92c-ec12-4216-aa82-3b51a01ade7f

import Mathlib
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_7c.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedRestrict
import Theorems.hex_5e.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mk_20a45fd85dcb
import Theorems.hex_14.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_mul_6beb8eb04f03

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V W : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
theorem _root_.solution (hVW : V ≤ W) (T : Submonoid (MRingOver S ι)) (x y : LocalizedModule T (MRingOver S ι ⧸ V)) :
    locMap T (quotMap hVW) (x * y) = locMap T (quotMap hVW) x * locMap T (quotMap hVW) y := by
  induction x using LocalizedModule.induction_on with
  | h m t =>
    induction y using LocalizedModule.induction_on with
    | h m' t' =>
      rw [LocalizedModule.mk_mul_mk, locMap_mk, locMap_mk, locMap_mk, LocalizedModule.mk_mul_mk, quotMap_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
