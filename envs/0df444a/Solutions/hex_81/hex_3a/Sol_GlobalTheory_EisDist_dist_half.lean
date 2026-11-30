-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:06.493996+00:00
-- url     : https://prove2.me/submissions/80b30027-8688-4aa4-9f7d-a7fa89217cd3

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Theorems.hex_9c.hex_ab.Thm_GlobalTheory_EisDist_dist_frc_perm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (a : ℤ) :
    ∑ i ∈ range p, ((1 / 2 : ℚ) - frc (p * M) (a + M * i)) = 1 / 2 - frc M a := by
  have h := dist_frc_perm p M hp hM a (fun x : ℚ => (1 / 2 : ℚ) - x)
  rw [h]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hsum : (∑ k ∈ range (q + 1), (k : ℚ)) = (q + 1) * q / 2 := by
    have h0 := Finset.sum_range_id_mul_two (q + 1)
    simp only [Nat.add_sub_cancel] at h0
    have h' : ((∑ i ∈ range (q + 1), i : ℕ) : ℚ) * 2 = ((q + 1) * q : ℕ) := by exact_mod_cast h0
    push_cast at h'
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, hsum]
  simp only [nsmul_eq_mul]
  push_cast
  field_simp
  ring
end GlobalTheory.EisDist
