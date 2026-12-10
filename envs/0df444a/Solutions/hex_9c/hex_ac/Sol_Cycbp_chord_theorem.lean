-- Prove2me | solution 1 for Cycbp.chord_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:02:28.356245+00:00
-- url     : https://prove2.me/submissions/01ef6bad-276d-413d-910f-82a3c1722cb0

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_a4.hex_b3.Thm_Cycbp_stepE
import Theorems.hex_2b.hex_48.Thm_Cycbp_stepF
import Theorems.hex_f2.hex_5b.Thm_Cycbp_Cl_one_two
import Theorems.hex_d1.hex_4c.Thm_Cycbp_Arc_finish
import Theorems.hex_cb.hex_08.Thm_Cycbp_Arc_one_three
import Theorems.hex_97.hex_c3.Thm_Cycbp_Bip_one
import Theorems.hex_dc.hex_4d.Thm_Cycbp_stepP
import Theorems.hex_17.hex_1e.Thm_Cycbp_stepP_hub
import Theorems.hex_91.hex_f6.Thm_Cycbp_stepK_top
import Theorems.hex_f9.hex_4a.Thm_Cycbp_stepK_cl

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

/-- Cycle edges in any orientation and through the wrap, by representatives. -/
theorem JJ_cyc' (hk2 : 2 ≤ k) (j i : ℕ) {x y : ℤ}
    (h : y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact JJ_cyc hk2 j i x
  · exact (JJ_cyc hk2 j i y).symm
  · rw [← cv_add_k hk (x + 1 - k), show x + 1 - k + k = x + 1 by ring]
    exact JJ_cyc hk2 j i x
  · rw [← cv_add_k hk (y + 1 - k), show y + 1 - k + k = y + 1 by ring]
    exact (JJ_cyc hk2 j i y).symm

end J

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

/-- From `Cl(i₀)` (`j` even, `k` odd, `i₀ ≥ 1`), `J_{i₁+1}` is complete, `j + 2i₁ + 1 = k`. -/
theorem Cl_finish (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    {i₀ : ℕ} (hi : 1 ≤ i₀) (hroom : j + 2 * i₀ + 1 ≤ k) (H : HoldsCl k j i₀ (by omega)) :
    JJ k j ((k - 1 - j) / 2 + 1) = ⊤ := by
  have chain : ∀ t, i₀ + t ≤ (k - 1 - j) / 2 → HoldsCl k j (i₀ + t) (by omega) := by
    intro t
    induction t with
    | zero => intro _; exact H
    | succ t ih =>
      intro ht
      exact stepE hk5 hj2 hje (i := i₀ + t) (by omega) (by omega) (ih (by omega))
  have h := chain ((k - 1 - j) / 2 - i₀) (by omega)
  rw [show i₀ + ((k - 1 - j) / 2 - i₀) = (k - 1 - j) / 2 by omega] at h
  exact stepF hk5 hj2 (by omega) (by omega) h

/-- **Chord theorem, `j = 2`:** `J(k,2)` is complete after `h = (k-1)/2` rounds (odd `k ≥ 5`). -/
theorem chord_two (hk5 : 5 ≤ k) (hko : k % 2 = 1) : JJ k 2 ((k - 1) / 2) = ⊤ := by
  have := Cl_finish hk5 hko (j := 2) le_rfl rfl le_rfl (by omega) (Cl_one_two hk5)
  rwa [show (k - 1 - 2) / 2 + 1 = (k - 1) / 2 by omega] at this

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- **Chord theorem, `j = 3`:** `J(k,3)` is complete after `h = (k-1)/2` rounds (odd `k ≥ 7`). -/
theorem chord_three (hk7 : 7 ≤ k) (hko : k % 2 = 1) : JJ k 3 ((k - 1) / 2) = ⊤ := by
  have := Arc_finish (by omega) hko (j := 3) le_rfl rfl (i₀ := 1) (by omega) (by omega)
    (Arc_one_three (by omega))
  rwa [show (k - 2 - 3) / 2 + 2 = (k - 1) / 2 by omega] at this

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `Bip(i₀) = Arc(i₀)` for odd `j = 2i₀ + 1` (the gap pair `c_{i₀} c_{i₀+1}` is a cycle edge). -/
theorem Bip_to_Arc (hk5 : 5 ≤ k) {j i : ℕ} (hi0 : 2 * i + 1 = j) (H : HoldsBip k j i (by omega)) :
    HoldsArc k j i (by omega) := by
  have hk2 : 2 ≤ k := by omega
  intro x y hA
  unfold Arc at hA
  by_cases hc : y = x + 1 ∨ x = y + 1
  · rcases hc with hc | hc
    · exact JJ_cyc' hk2 j i (Or.inl hc)
    · exact JJ_cyc' hk2 j i (Or.inr (Or.inl hc))
  exact H x y (by unfold Bip Wm BicP Gap; omega)

/-- The chain of Bip's: `Bip(1) → ⋯ → Bip(i)` while `|X| ≥ 2`. -/
theorem Bip_chain (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjh : 2 * j + 1 ≤ k) :
    ∀ t, 2 * (1 + t) + 1 ≤ j → HoldsBip k j (1 + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact Bip_one hk5 hj4 (by omega)
  | succ t ih =>
    intro ht
    exact stepP hk5 (i := 1 + t) (by omega) (by omega) hjh (ih (by omega)) (by omega)

/-- **Chord theorem, odd `j ≥ 5`:** `J(k,j)` is complete after `h - (j-1)/2 + 1` rounds. -/
theorem chord_odd (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj5 : 5 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j + 1 ≤ k) : JJ k j ((k - 1) / 2 - (j - 1) / 2 + 1) = ⊤ := by
  have hB := Bip_chain hk5 (j := j) (by omega) hjh ((j - 1) / 2 - 1) (by omega)
  rw [show 1 + ((j - 1) / 2 - 1) = (j - 1) / 2 by omega] at hB
  have hA := Bip_to_Arc hk5 (i := (j - 1) / 2) (by omega) hB
  have := Arc_finish hk5 hko (by omega) hjo (i₀ := (j - 1) / 2) (by omega) (by omega) hA
  rwa [show (k - 2 - j) / 2 + 2 = (k - 1) / 2 - (j - 1) / 2 + 1 by omega] at this

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

/-- **Chord theorem, even `j ≥ 4`.** -/
theorem chord_even (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj4 : 4 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j + 1 ≤ k) : JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by
  have hB := Bip_chain hk5 (j := j) hj4 hjh (j / 2 - 2) (by omega)
  rw [show 1 + (j / 2 - 2) = j / 2 - 1 by omega] at hB
  have hH := stepP_hub hk5 (i := j / 2 - 1) (by omega) (by omega) hjh hB
  rw [show j / 2 - 1 + 1 = j / 2 by omega] at hH
  rcases (by omega : k = 2 * j + 1 ∨ 2 * j + 3 ≤ k) with hk | hk
  · have := stepK_top hk5 (g := j / 2) (by omega) (by omega) hjh hH hk
    rwa [show j / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this
  · have hC := stepK_cl hk5 (g := j / 2) (by omega) (by omega) hjh hH hk
    have := Cl_finish hk5 hko (by omega) hje (i₀ := j / 2 + 1) (by omega) (by omega) hC
    rwa [show (k - 1 - j) / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
variable {k : ℕ}

/-- **Chord theorem (upper bound).** For odd `k ≥ 5`, `h = (k-1)/2` and `2 ≤ j ≤ h`, the graph after
`h - ⌊j/2⌋ + 1` rounds of the process on `J(k,j)` is complete. -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hjh : j ≤ (k - 1) / 2) :
    JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by
  rcases (by omega : j = 2 ∨ j = 3 ∨ (5 ≤ j ∧ j % 2 = 1) ∨ (4 ≤ j ∧ j % 2 = 0)) with h | h | h | h
  · subst h
    have := chord_two hk5 hko
    rwa [show (k - 1) / 2 - 2 / 2 + 1 = (k - 1) / 2 by omega]
  · subst h
    have := chord_three (by omega) hko
    rwa [show (k - 1) / 2 - 3 / 2 + 1 = (k - 1) / 2 by omega]
  · have := chord_odd hk5 hko h.1 h.2 (by omega)
    rwa [show (k - 1) / 2 - (j - 1) / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this
  · exact chord_even hk5 hko h.1 h.2 (by omega)
