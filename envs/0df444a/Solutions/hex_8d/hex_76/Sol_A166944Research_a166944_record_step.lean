-- Prove2me | solution 1 for A166944Research.a166944_record_step
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T09:50:01.559805+00:00
-- url     : https://prove2.me/submissions/80a57b56-e842-4fc3-9153-36367fa19e51

import Definitions.hex_7e.hex_87.Def_a166944_record_core
import Definitions.hex_16.hex_d8.Def_a166944_moving_horizon
import Definitions.hex_7c.hex_cf.Def_a166944_B
import Definitions.hex_dc.hex_22.Def_a166944_factor_layer

namespace A166944Research
private theorem local_d_eq (j : Nat) :
    d (j + 2) = if (j + 2) % 2 = 0 then Nat.gcd (j + 2) (a (j + 1))
      else Nat.gcd j (a (j + 1)) := by
  unfold d
  simp only [show j + 2 - 1 = j + 1 by omega, a, Nat.add_sub_cancel]
  split <;> omega

private theorem local_odd_of_dvd {g x : Nat} (hx : x % 2 = 1) (hg : g ∣ x) :
    g % 2 = 1 := by
  obtain ⟨k, rfl⟩ := hg
  rw [Nat.mul_mod] at hx
  by_contra! hh
  have hzero : g % 2 = 0 := by omega
  simp [hzero] at hx

private theorem local_a_bounds (n : Nat) : n + 2 ≤ a (n + 2) ∧ a (n + 2) % 2 = (n + 2) % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hle, hpar⟩ := ih
    change n + 3 ≤ a (n + 3) ∧ a (n + 3) % 2 = (n + 3) % 2
    change n + 3 ≤ (if (n + 3) % 2 = 0 then a (n + 2) + Nat.gcd (n + 3) (a (n + 2))
                    else a (n + 2) + Nat.gcd (n + 1) (a (n + 2))) ∧ _
    rw [show a (n + 3) = (if (n + 3) % 2 = 0 then a (n + 2) + Nat.gcd (n + 3) (a (n + 2))
                    else a (n + 2) + Nat.gcd (n + 1) (a (n + 2))) from rfl]
    split <;> rename_i he
    · have hodd : a (n + 2) % 2 = 1 := by omega
      have hg := local_odd_of_dvd hodd (Nat.gcd_dvd_right (n + 3) (a (n + 2)))
      constructor <;> omega
    · have hodd : (n + 1) % 2 = 1 := by omega
      have hg := local_odd_of_dvd hodd (Nat.gcd_dvd_left (n + 1) (a (n + 2)))
      constructor <;> omega

private theorem local_a_bound {r : Nat} (hr : 2 ≤ r) : r ≤ a r ∧ a r % 2 = r % 2 := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, r = n + 2 := ⟨r - 2, by omega⟩
  exact local_a_bounds n

private theorem local_d_odd {r : Nat} (hr : 3 ≤ r) : d r % 2 = 1 := by
  have h1 := (local_a_bound (r := r) (by omega)).2
  have h2 := (local_a_bound (r := r - 1) (by omega)).2
  obtain ⟨n, rfl⟩ : ∃ n : Nat, r = n + 2 := ⟨r - 2, by omega⟩
  have hle : a (n + 1) ≤ a (n + 2) := by
    change a (n + 1) ≤ (if (n + 2) % 2 = 0 then a (n + 1) + Nat.gcd (n + 2) (a (n + 1))
        else a (n + 1) + Nat.gcd n (a (n + 1)))
    split <;> omega
  unfold d
  rw [show n + 2 - 1 = n + 1 by omega] at h2 ⊢
  omega

private theorem local_D_even {r : Nat} (hr : 2 ≤ r) : D r % 2 = 0 := by
  obtain ⟨hle, hpar⟩ := local_a_bound hr
  unfold D
  omega

private theorem local_D_update {r : Nat} (hr : 3 ≤ r) : D r + 1 = D (r - 1) + d r := by
  have hprev := (local_a_bound (r := r - 1) (by omega)).1
  have hcurr := (local_a_bound (r := r) (by omega)).1
  obtain ⟨n, rfl⟩ : ∃ n : Nat, r = n + 2 := ⟨r - 2, by omega⟩
  have hle : a (n + 1) ≤ a (n + 2) := by
    change a (n + 1) ≤ (if (n + 2) % 2 = 0 then a (n + 1) + Nat.gcd (n + 2) (a (n + 1))
        else a (n + 1) + Nat.gcd n (a (n + 1)))
    split <;> omega
  unfold D d
  rw [show n + 2 - 1 = n + 1 by omega] at hprev ⊢
  omega
end A166944Research

open A166944Research
namespace A166944Research

theorem _root_.solution {M C : Nat}
    (hT : IsGreaterTwinPrime M) (hM : 5 < M)
    (hnext : IsAttainedPreviousMaximum M (C + 2))
    (hd : d (C + 3) = C + 1)
    (hminus : NoProperFactor (C - 1)) (hplus : NoProperFactor (C + 1)) :
    IsGreaterTwinPrime (C + 1) := by
  obtain ⟨r, hr, hrC, hrd⟩ := hnext.2
  have hdle : d r ≤ r := by
    obtain ⟨j, hj⟩ : ∃ j : Nat, r = j + 2 := ⟨r - 2, by omega⟩
    subst r
    rw [local_d_eq]
    split
    · exact Nat.gcd_le_left _ (by omega)
    · have hjp : 0 < j := by omega
      exact (Nat.gcd_le_left _ hjp).trans (by omega)
  have primeOf {N : Nat} (hN : 2 ≤ N) (hF : NoProperFactor N) : N.Prime :=
    Nat.prime_def_lt'.2 ⟨hN, fun f hf hlt => hF ⟨f,hlt⟩ hf⟩
  have hp := primeOf (N := C + 1) (by omega) hplus
  have hm := primeOf (N := C - 1) (by omega) hminus
  exact ⟨hp, by simpa only [show C + 1 - 2 = C - 1 by omega] using hm⟩


end A166944Research
