-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.inv_mem_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:59.768747+00:00
-- url     : https://prove2.me/submissions/4b622b8a-fa52-4cff-9c1e-55132fbf3299

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (k : Fin (n + 1)) :
    (((t k)⁻¹ : Rˣ) : R) ∈ torusS K t Finset.univ := by
  have h := tpow_mem_torusS (K := K) t Finset.univ (Pi.single k (-1)) ⟨fun k hk => absurd (Finset.mem_univ _) hk,
    fun h => absurd (Finset.mem_univ _) h⟩
  rwa [ra_tpow_single, zpow_neg_one] at h
end CrystallineSemistableComparison.Pb
