-- Prove2me | solution 1 for GlobalTheory.PowerSumSmul.psum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:42.0043+00:00
-- url     : https://prove2.me/submissions/0034a0d6-c5d6-4a19-b3c3-7ea43812a5d1

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Theorems.hex_5a.hex_cf.Thm_GlobalTheory_PowerSumSmul_ext_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.PowerSumSmul
theorem _root_.solution (r : ι → Fin N → ℝ) (τ : ι) {m : ℕ} (hm : m ≤ N) :
    psum r τ m = ∑ k ∈ range m, ext (r τ) k := by
  unfold psum
  rw [Finset.sum_filter]
  have e1 : ∑ k : Fin N, (if k.val < m then r τ k else 0) =
      ∑ k : Fin N, (fun i => if i < m then ext (r τ) i else 0) k.val :=
    Finset.sum_congr rfl fun k _ => by simp only [ext_fin]
  rw [e1, Fin.sum_univ_eq_sum_range (fun i => if i < m then ext (r τ) i else 0) N, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega
end GlobalTheory.PowerSumSmul
