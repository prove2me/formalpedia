-- Prove2me | solution 1 for YM195.thm5_universal_prefix_sign_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:36:25.962627+00:00
-- url     : https://prove2.me/submissions/ad6e6293-9a0b-4362-b3a1-4902fbd8e661

theorem solution (a b : Bool) (h : (a = true) → (b = true)) :
    let na : Nat := if a then 1 else 0
    let nb : Nat := if b then 1 else 0
    (2 * nb - 2 * na = 0) ∨ (2 * nb - 2 * na = 2) := by
  cases a with
  | false =>
    cases b with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  | true =>
    have hb : b = true := h rfl
    cases hb
    exact Or.inl rfl
