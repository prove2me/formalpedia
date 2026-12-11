-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.u3_zero_entry_four_atom_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:15:06.821648+00:00
-- url     : https://prove2.me/submissions/d0efed39-9339-4032-af6b-753ffd340019

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (w1 w2 : GInt)
    (hw1 : w1.normSq = 1) (hw2 : w2.normSq = 1) :
    let i := GInt.imUnit
    let ni := GInt.neg GInt.imUnit
    -- (1,2) entry: (-i) + (-i) + i + i = 0
    (ni + ni + i + i = GInt.zero) ∧
    -- (1,3) entry: w1^* + (-w1)^* + w2^* + (-w2)^* = 0
    (w1.conj + (GInt.neg w1).conj + w2.conj + (GInt.neg w2).conj = GInt.zero) ∧
    -- (2,3) entry: i*w1^* + i*(-w1)^* + (-i)*w2^* + (-i)*(-w2)^* = 0
    (i * w1.conj + i * (GInt.neg w1).conj + ni * w2.conj + ni * (GInt.neg w2).conj = GInt.zero) ∧
    -- (3,3) entry: |w1|^2 + |-w1|^2 + |w2|^2 + |-w2|^2 = 4
    (w1.normSq + (GInt.neg w1).normSq + w2.normSq + (GInt.neg w2).normSq = 4) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · cases w1 with | mk a b =>
    cases w2 with | mk c d =>
    change (⟨a + -a + c + -c, -b + - -b + -d + - -d⟩ : GInt) = ⟨0, 0⟩
    congr 1 <;> omega
  · cases w1 with | mk a b =>
    cases w2 with | mk c d =>
    change (⟨(0 * a - 1 * -b) + (0 * -a - 1 * - -b) + ((-0) * c - (-1) * -d) + ((-0) * -c - (-1) * - -d),
             (0 * -b + 1 * a) + (0 * - -b + 1 * -a) + ((-0) * -d + (-1) * c) + ((-0) * - -d + (-1) * -c)⟩ : GInt) = ⟨0, 0⟩
    congr 1 <;> omega
  · cases w1 with | mk a b =>
    cases w2 with | mk c d =>
    dsimp [GInt.normSq, GInt.neg] at *
    have h1 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    have h2 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
    have h3 : (-c) * (-c) = c * c := Int.neg_mul_neg c c
    have h4 : (-d) * (-d) = d * d := Int.neg_mul_neg d d
    omega
