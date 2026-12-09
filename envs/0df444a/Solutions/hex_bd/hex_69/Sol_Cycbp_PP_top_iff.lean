-- Prove2me | solution 1 for Cycbp.PP_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:04:52.771823+00:00
-- url     : https://prove2.me/submissions/a87fc073-73f8-4037-bcb7-4e03c4199eb1

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_7a.hex_a4.Thm_Cycbp_inSig_iff_closure
import Theorems.hex_2e.hex_69.Thm_Cycbp_signed_diff
import Theorems.hex_40.hex_07.Thm_Cycbp_PP_of_inSig

namespace Cycbp

theorem coprime_sub_two {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) : Nat.Coprime (k - 2) k := by
  have h2 : Nat.gcd (k - 2) k ∣ 2 := by
    have := Nat.dvd_sub (Nat.gcd_dvd_right (k - 2) k) (Nat.gcd_dvd_left (k - 2) k)
    rwa [show k - (k - 2) = 2 by omega] at this
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
  · exact h
  · exfalso
    have : 2 ∣ k := h ▸ Nat.gcd_dvd_right (k - 2) k
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)

theorem F_eq_frob {k : ℕ} (hk : 5 ≤ k) : (k - 2) * k - (k - 2) - k = F k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 2) * (j + 5) = j * j + 8 * j + 15 := by
    rw [show j + 5 - 2 = j + 3 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

/-- **Sylvester (a).** `F ∉ Σ`. -/
theorem not_inSig_F {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) : ¬ InSig k (F k) := by
  have h := (frobeniusNumber_iff.mp
    (frobeniusNumber_pair (coprime_sub_two hk hodd) (by omega) (by omega))).1
  rw [F_eq_frob hk] at h
  rw [inSig_iff_closure hk]
  exact h

/-- **Sylvester (b).** Every integer `X > F` lies in Σ. -/
theorem inSig_of_gt {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) {X : ℤ} (hX : (F k : ℤ) < X) :
    InSig k X := by
  have h := (frobeniusNumber_iff.mp
    (frobeniusNumber_pair (coprime_sub_two hk hodd) (by omega) (by omega))).2
  rw [F_eq_frob hk] at h
  obtain ⟨Y, rfl⟩ : ∃ Y : ℕ, X = Y := ⟨X.toNat, by omega⟩
  rw [inSig_iff_closure hk]
  exact h Y (by exact_mod_cast hX)

end Cycbp

namespace Cycbp

open SimpleGraph

/-- `b² = F + 2b + 1`, i.e. `b² − F = 2k − 1`. -/
theorem sq_eq_F {k : ℕ} (hk5 : 5 ≤ k) : (k - 1) ^ 2 = F k + 2 * (k - 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 1) ^ 2 = j * j + 8 * j + 16 := by
    rw [show j + 5 - 1 = j + 4 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

end Cycbp

open Cycbp
open SimpleGraph

/-- **Corollary (a).** For `n ≥ 2b` and `i ≥ 2`: `P_n^i` is complete iff `n ≤ b^i − F`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) : PP k n i = ⊤ ↔ n + F k ≤ (k - 1) ^ i := by
  have hoddk : Odd k := Nat.odd_iff.mpr hodd
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  constructor
  · intro htop
    by_contra hlt
    push Not at hlt
    -- the pair {0, b^i − F} has deficit F ∉ Σ
    have hb2 : (k - 1) ^ 2 ≤ (k - 1) ^ i := Nat.pow_le_pow_right (by omega) hi
    have hsq := sq_eq_F hk5
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨(k - 1) ^ i - F k, by omega⟩
    have hxy : x ≠ y := fun e => by
      have := congrArg Fin.val e; simp only [x, y] at this; omega
    have hadj : (PP k n i).Adj x y := by rw [htop]; exact hxy
    have := signed_diff hk5 i (by omega) x y hadj
    apply not_inSig_F hk5 hoddk
    convert this using 1
    simp only [x, y]
    push_cast [show F k ≤ (k - 1) ^ i by omega, hk1]
    ring
  · intro hle
    ext x y
    simp only [top_adj]
    constructor
    · intro h; exact (PP k n i).ne_of_adj h
    intro hne
    have hx := x.isLt
    have hy := y.isLt
    -- every difference d ≤ n − 1 has deficit ≥ F + 1
    have key : ∀ u v : Fin n, u.val < v.val → (PP k n i).Adj u v := by
      intro u v huv
      have := v.isLt
      refine PP_of_inSig hk5 hodd hn hi huv (inSig_of_gt hk5 hoddk ?_)
      have h' : ((n + F k : ℕ) : ℤ) ≤ (((k - 1) ^ i : ℕ) : ℤ) := by exact_mod_cast hle
      push_cast [hk1] at h'
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key x y h
    · exact (key y x h).symm
