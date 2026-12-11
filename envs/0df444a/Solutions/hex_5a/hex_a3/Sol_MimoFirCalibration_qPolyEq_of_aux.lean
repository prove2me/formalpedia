-- Prove2me | solution 1 for MimoFirCalibration.qPolyEq_of_aux
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:58:29.386803+00:00
-- url     : https://prove2.me/submissions/3e0945ac-23e2-42ec-ad27-2417ebf1ac0f

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {p q : QPoly} : ∀ (n : Nat),
    qPolyEqbAux p q n = true → ∀ k < n, qEq (qPolyCoeffAt p k) (qPolyCoeffAt q k) := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    simp only [qPolyEqbAux, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact ih h.2 k hk
    · subst hk
      have := h.1
      simpa [qEqb, qEq] using this
