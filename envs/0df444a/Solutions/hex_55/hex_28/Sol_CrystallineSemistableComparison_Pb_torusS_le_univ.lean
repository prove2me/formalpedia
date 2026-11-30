-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.torusS_le_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:12.149031+00:00
-- url     : https://prove2.me/submissions/d8a9e979-66a6-4a53-9b01-0f90b44fed10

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
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (S : Finset (Fin (n + 2))) :
    torusS K t S ≤ torusS K t Finset.univ :=
  Algebra.adjoin_mono (Set.image_mono fun m _ => ⟨fun k hk => absurd (Finset.mem_univ _) hk,
    fun h => absurd (Finset.mem_univ _) h⟩)
end CrystallineSemistableComparison.Pb
