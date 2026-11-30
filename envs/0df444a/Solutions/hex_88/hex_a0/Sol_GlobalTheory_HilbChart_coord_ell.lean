-- Prove2me | solution 1 for GlobalTheory.HilbChart.coord_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:45.536688+00:00
-- url     : https://prove2.me/submissions/dbedaf61-2f4e-449b-86f9-e05df9065535

import Mathlib
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
import Theorems.hex_b2.hex_cc.Thm_GlobalTheory_HilbChart_coord_one_tmul_basis
import Theorems.hex_8d.hex_06.Thm_GlobalTheory_HilbChart_sum_smul_single
import Theorems.hex_10.hex_f2.Thm_GlobalTheory_HilbChart_coord_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbChart
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {N r : ℕ}
  (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {S : Type} [CommRing S] [Algebra A S]
namespace GlobalTheory.HilbChart
theorem _root_.solution {c : Fin N → Fin r → S} (hc : ∀ k k', c (σ k) k' = Pi.single (M := fun _ => S) k 1 k')
    (m : Fin N) : coord e c (ell e σ c m) = 0 := by
  simp only [ell, map_sub, map_sum, map_smul, coord_one_tmul_basis, coord_sigma σ hc, sum_smul_single, sub_self]
end GlobalTheory.HilbChart
