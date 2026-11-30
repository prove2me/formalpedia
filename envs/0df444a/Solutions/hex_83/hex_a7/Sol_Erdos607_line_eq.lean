-- Prove2me | solution 1 for Erdos607.line_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:18:55.429776+00:00
-- url     : https://prove2.me/submissions/ea18b33d-5261-43f6-9c06-c469aee6b113

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution
    (a b d : ℝ × ℝ) (hab : a ≠ b) (hdna : d ≠ a)
    (hcd : collinear a b d) :
    ∀ x : ℝ × ℝ, collinear a b x ↔ collinear a d x := by
  intro x
  set db1 := b.1 - a.1 with db1def
  set db2 := b.2 - a.2 with db2def
  set dd1 := d.1 - a.1 with dd1def
  set dd2 := d.2 - a.2 with dd2def
  set dx1 := x.1 - a.1 with dx1def
  set dx2 := x.2 - a.2 with dx2def
  have hcdeq : db1 * dd2 = db2 * dd1 := by
    simp only [collinear] at hcd
    exact hcd
  have hBnz : db1 ≠ 0 ∨ db2 ≠ 0 := by
    by_contra h
    push_neg at h
    have : a = b := by
      ext <;> linarith [db1def, db2def, h.1, h.2]
    contradiction
  have hDnz : dd1 ≠ 0 ∨ dd2 ≠ 0 := by
    by_contra h
    push_neg at h
    have : d = a := by
      ext <;> linarith [dd1def, dd2def, h.1, h.2]
    contradiction
  have hkey1 : (db1 * dx2 - db2 * dx1) * dd1 = db1 * (dd1 * dx2 - dd2 * dx1) := by
    linear_combination hcdeq * dx1
  have hkey2 : (db1 * dx2 - db2 * dx1) * dd2 = db2 * (dd1 * dx2 - dd2 * dx1) := by
    linear_combination hcdeq * dx2
  simp only [collinear]
  constructor
  · -- B×X = 0 → D×X = 0
    intro h
    have hEB : db1 * dx2 - db2 * dx1 = 0 := by linarith
    have h1 : db2 * (dd1 * dx2 - dd2 * dx1) = 0 := by rw [← hkey2, hEB, zero_mul]
    have h2 : db1 * (dd1 * dx2 - dd2 * dx1) = 0 := by rw [← hkey1, hEB, zero_mul]
    rcases hBnz with (hdb1 | hdb2)
    · have : dd1 * dx2 - dd2 * dx1 = 0 := by
        rcases (mul_eq_zero.mp h2) with (hdb1' | hed)
        · contradiction
        · exact hed
      linarith
    · have : dd1 * dx2 - dd2 * dx1 = 0 := by
        rcases (mul_eq_zero.mp h1) with (hed | hdb2')
        · contradiction
        · exact hdb2'
      linarith
  · -- D×X = 0 → B×X = 0
    intro h
    have hED : dd1 * dx2 - dd2 * dx1 = 0 := by linarith
    have h1 : (db1 * dx2 - db2 * dx1) * dd1 = 0 := by rw [hkey1, hED, mul_zero]
    have h2 : (db1 * dx2 - db2 * dx1) * dd2 = 0 := by rw [hkey2, hED, mul_zero]
    rcases hDnz with (hdd1 | hdd2)
    · have : db1 * dx2 - db2 * dx1 = 0 := by
        rcases (mul_eq_zero.mp h1) with (heb | hdd1')
        · exact heb
        · contradiction
      linarith
    · have : db1 * dx2 - db2 * dx1 = 0 := by
        rcases (mul_eq_zero.mp h2) with (heb | hdd2')
        · exact heb
        · contradiction
      linarith
end Erdos607
