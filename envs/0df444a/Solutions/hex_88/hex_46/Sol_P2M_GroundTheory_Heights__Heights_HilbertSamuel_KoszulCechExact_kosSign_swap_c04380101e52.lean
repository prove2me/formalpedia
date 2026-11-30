-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_swap_c04380101e52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:21:34.385963+00:00
-- url     : https://prove2.me/submissions/7e92c820-4e68-4e08-985c-fcc9a7f87bcd

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
import Theorems.hex_34.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_kosSign_insert_4102316eba3f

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
variable {L : Type*} [CommRing L] {R : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
theorem _root_.solution {J : Finset (Fin R)} {j k : Fin R} (hj : j ∉ J) (hk : k ∈ J) (hjk : j ≠ k) :
    kosSign J j * kosSign (insert j (J.erase k)) k = -(kosSign (J.erase k) k * kosSign (J.erase k) j) := by
  have hjA : j ∉ J.erase k := fun h => hj (Finset.mem_of_mem_erase h)
  have hkA : k ∉ J.erase k := Finset.notMem_erase k J
  have e : kosSign J j = kosSign (insert k (J.erase k)) j := by rw [Finset.insert_erase hk]
  rw [e, kosSign_insert _ hkA, kosSign_insert _ hjA]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
