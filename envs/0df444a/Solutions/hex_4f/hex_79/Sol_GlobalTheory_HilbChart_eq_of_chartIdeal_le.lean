-- Prove2me | solution 1 for GlobalTheory.HilbChart.eq_of_chartIdeal_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:54:07.546462+00:00
-- url     : https://prove2.me/submissions/f03011c8-1c84-4e7e-b51b-b3557abca8d0

import Mathlib
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
import Theorems.hex_b2.hex_cc.Thm_GlobalTheory_HilbChart_coord_one_tmul_basis
import Theorems.hex_8d.hex_06.Thm_GlobalTheory_HilbChart_sum_smul_single
import Theorems.hex_10.hex_f2.Thm_GlobalTheory_HilbChart_coord_sigma
import Theorems.hex_04.hex_bf.Thm_GlobalTheory_HilbChart_mem_chartIdeal_iff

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
variable {S' : Type} [CommRing S'] [Algebra A S']
namespace GlobalTheory.HilbChart
theorem _root_.solution {c d : Fin N → Fin r → S} (hc : IsChart e σ c)
    (h : chartIdeal e σ d ≤ chartIdeal e σ c) : c = d := by
  funext m
  have h1 := (mem_chartIdeal_iff e σ hc _).1 (h (Ideal.subset_span ⟨m, rfl⟩))
  simp only [ell, map_sub, map_sum, map_smul, coord_one_tmul_basis, coord_sigma σ hc.1,
    sum_smul_single] at h1
  exact sub_eq_zero.1 h1
end GlobalTheory.HilbChart
