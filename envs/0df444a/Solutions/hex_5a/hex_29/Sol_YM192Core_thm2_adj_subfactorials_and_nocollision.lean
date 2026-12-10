-- Prove2me | solution 1 for YM192Core.thm2_adj_subfactorials_and_nocollision
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:43:05.625121+00:00
-- url     : https://prove2.me/submissions/7e9fcd77-e3c5-4a51-8f67-340b975f74a5

theorem solution :
    (24 + 6 * 2 + 1 = 9 + 4 * 6 + 4 * 1)
    ∧ (720 + 15 * 24 + 15 * 2 + 1 = 265 + 6 * 120 + 20 * 6 + 6 * 1)
    ∧ (∀ (c N : Nat), N > 0 → c * N = 0 → c = 0) :=
  ⟨rfl, rfl, fun c N hN hEq =>
    match c, N, hN, hEq with
    | 0, _, _, _ => rfl
    | _ + 1, 0, hN, _ => False.elim (Nat.lt_irrefl 0 hN)
    | _ + 1, _ + 1, _, hEq => Nat.noConfusion hEq⟩
