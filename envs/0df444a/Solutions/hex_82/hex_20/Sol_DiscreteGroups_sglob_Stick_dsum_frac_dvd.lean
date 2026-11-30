-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.dsum_frac_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:21.588189+00:00
-- url     : https://prove2.me/submissions/86777148-f6f9-4054-8d3e-0d375742ef33

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Theorems.hex_d9.hex_57.Thm_DiscreteGroups_sglob_Stick_dsum_zero
import Theorems.hex_6a.hex_5f.Thm_DiscreteGroups_sglob_Stick_dsum_frac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {f N d b : ℕ} (hN : N * d = p ^ f - 1) (hb : b < N) :
    (p - 1) * ∑ i ∈ Finset.range f, p ^ i * b % N = N * dsum p (d * b) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hf : f = 0 := by
      by_contra hf
      have : p ^ 1 ≤ p ^ f := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hf)
      simp at hN this
      omega
    subst hf
    simp [dsum_zero]
  · have ha : d * b < p ^ f - 1 := by
      rw [← hN, mul_comm N d]
      exact Nat.mul_lt_mul_of_pos_left hb hd
    have h := dsum_frac hp ha
    rw [← hN] at h
    have h2 : ∑ i ∈ Finset.range f, p ^ i * (d * b) % (N * d)
        = d * ∑ i ∈ Finset.range f, p ^ i * b % N := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm N d, mul_left_comm, Nat.mul_mod_mul_left]
    rw [h2] at h
    apply Nat.eq_of_mul_eq_mul_left hd
    calc d * ((p - 1) * ∑ i ∈ Finset.range f, p ^ i * b % N)
        = (p - 1) * (d * ∑ i ∈ Finset.range f, p ^ i * b % N) := by ring
      _ = N * d * dsum p (d * b) := h
      _ = d * (N * dsum p (d * b)) := by ring
end DiscreteGroups.sglob.Stick
