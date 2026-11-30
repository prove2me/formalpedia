-- Prove2me | solution 1 for BaseChangeColon.classes_add_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:43.560849+00:00
-- url     : https://prove2.me/submissions/c22e3afd-d0c7-4ca8-8c78-6fb722d73244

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
theorem _root_.solution (cls : σ → G) (ν μ : σ →₀ ℕ) (Q : List G) :
    (((ν + μ).toMultiset.map cls).toList ++ Q).Perm
      ((ν.toMultiset.map cls).toList ++ ((μ.toMultiset.map cls).toList ++ Q)) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add]
  simp only [Multiset.coe_toList, map_add, Multiset.map_add, add_assoc]
end BaseChangeColon
