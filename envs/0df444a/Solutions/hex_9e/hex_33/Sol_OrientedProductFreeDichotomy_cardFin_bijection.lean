-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_bijection
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:05:48.033896+00:00
-- url     : https://prove2.me/submissions/9967c862-fb38-460a-a071-6846d2297f2d

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_8a.hex_5c.Thm_OrientedProductFreeDichotomy_cardFin_congr
import Theorems.hex_df.hex_58.Thm_OrientedProductFreeDichotomy_cardFin_succ
import Theorems.hex_28.hex_c5.Thm_OrientedProductFreeDichotomy_cardFin_swap
import Theorems.hex_3b.hex_23.Thm_OrientedProductFreeDichotomy_ite_eq_left_of
import Theorems.hex_3e.hex_a6.Thm_OrientedProductFreeDichotomy_ite_eq_right_of
import Theorems.hex_5f.hex_93.Thm_OrientedProductFreeDichotomy_swapFin_self

open OrientedProductFreeDichotomy

theorem solution :
    ∀ {n : Nat} (P : Fin n → Bool) (f g : Fin n → Fin n),
      (∀ x : Fin n, g (f x) = x) →
      (∀ y : Fin n, f (g y) = y) →
      cardFin (fun x => P (f x)) = cardFin P
  | 0, _, _, _, _, _ => rfl
  | m + 1, P, f, g, hgf, hfg => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let y0 : Fin (m + 1) := f last
    let f' : Fin (m + 1) → Fin (m + 1) := fun x => swapFin y0 last (f x)
    let g' : Fin (m + 1) → Fin (m + 1) := fun y => g (swapFin y0 last y)
    let Q : Fin (m + 1) → Bool := fun y => P (swapFin y0 last y)
    have hPf : ∀ x : Fin (m + 1), P (f x) = Q (f' x) := by
      intro x
      dsimp [Q, f']
      rw [swapFin_self]
    have hf'_last : f' last = last := by
      dsimp [f', y0, swapFin]
      rw [ite_eq_left_of rfl]
    have hg'_last : g' last = last := by
      have h1 : swapFin y0 last last = y0 := by
        dsimp [swapFin]
        by_cases hly : last = y0
        · rw [ite_eq_left_of hly, hly]
        · rw [ite_eq_right_of hly, ite_eq_left_of rfl]
      dsimp [g', y0]
      rw [h1]
      exact hgf last
    have hgf' : ∀ x, g' (f' x) = x := by
      intro x
      dsimp [f', g']
      rw [swapFin_self, hgf]
    have hfg' : ∀ y, f' (g' y) = y := by
      intro y
      dsimp [f', g']
      rw [hfg, swapFin_self]
    have hf'_lt : ∀ x : Fin m, (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < m := by
      intro x
      have hle : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≤ m :=
        Nat.le_of_lt_succ (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt => exact hlt
      | inr heq =>
        have hf_eq : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = last := Fin.ext heq
        have h1 := congrArg g' hf_eq
        rw [hgf', hg'_last] at h1
        have hxm : x.val = m := congrArg Fin.val h1
        have hbad : x.val < m := x.isLt
        rw [hxm] at hbad
        exact absurd hbad (Nat.lt_irrefl m)
    have hg'_lt : ∀ y : Fin m, (g' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < m := by
      intro y
      have hle : (g' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val ≤ m :=
        Nat.le_of_lt_succ (g' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).isLt
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt => exact hlt
      | inr heq =>
        have hg_eq : g' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ = last := Fin.ext heq
        have h1 := congrArg f' hg_eq
        rw [hfg', hf'_last] at h1
        have hym : y.val = m := congrArg Fin.val h1
        have hbad : y.val < m := y.isLt
        rw [hym] at hbad
        exact absurd hbad (Nat.lt_irrefl m)
    let fm : Fin m → Fin m := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hf'_lt x⟩
    let gm : Fin m → Fin m := fun y => ⟨(g' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val, hg'_lt y⟩
    have hgfm : ∀ x : Fin m, gm (fm x) = x := by
      intro x
      apply Fin.ext
      dsimp [fm, gm]
      exact congrArg Fin.val (hgf' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
    have hfgm : ∀ y : Fin m, fm (gm y) = y := by
      intro y
      apply Fin.ext
      dsimp [fm, gm]
      exact congrArg Fin.val (hfg' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩)
    let Qm : Fin m → Bool := fun y => Q ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
    have hih := solution Qm fm gm hgfm hfgm
    calc cardFin (fun x => P (f x))
        = cardFin (fun x => Q (f' x)) := cardFin_congr _ _ hPf
      _ = cardFin (fun x : Fin m => Q (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)) +
            boolToNat (Q (f' last)) := cardFin_succ (fun x => Q (f' x))
      _ = cardFin (fun x : Fin m => Qm (fm x)) + boolToNat (Q last) := by
            rw [hf'_last]
      _ = cardFin Qm + boolToNat (Q last) := by rw [hih]
      _ = cardFin Q := (cardFin_succ Q).symm
      _ = cardFin P := cardFin_swap P y0 last
