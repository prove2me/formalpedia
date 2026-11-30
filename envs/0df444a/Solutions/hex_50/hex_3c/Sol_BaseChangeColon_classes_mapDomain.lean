-- Prove2me | solution 1 for BaseChangeColon.classes_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:31:24.511129+00:00
-- url     : https://prove2.me/submissions/0305d164-bce4-4f0d-a38c-a0b09b62bb50

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}
namespace BaseChangeColon
theorem _root_.solution (e : σ → σ') (cls : σ' → G) (μ : σ →₀ ℕ) :
    ((μ.mapDomain e).toMultiset.map cls).toList = (μ.toMultiset.map (cls ∘ e)).toList := by
  rw [← Finsupp.toMultiset_map, Multiset.map_map]
end BaseChangeColon
