-- Prove2me | solution 1 for Airr_82VRRK.pi_half_parity_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:19:04.235406+00:00
-- url     : https://prove2.me/submissions/98660e3d-de1e-412f-a72a-b7851e539580

theorem solution :
    ∀ k m : Nat, 2 * k + 1 ≠ 2 * m := by
  intro k
  induction k with
  | zero =>
      intro m h
      cases m with
      | zero => exact Nat.noConfusion h
      | succ m' =>
          have h1 : 1 = 2 * m' + 2 := h
          have h2 : 0 = 2 * m' + 1 := Nat.succ.inj h1
          exact Nat.noConfusion h2
  | succ k ih =>
      intro m h
      cases m with
      | zero => exact Nat.noConfusion h
      | succ m' =>
          have h1 : 2 * k + 1 + 2 = 2 * m' + 2 := h
          have h2 : 2 * k + 1 + 1 = 2 * m' + 1 := Nat.succ.inj h1
          have h3 : 2 * k + 1 = 2 * m' := Nat.succ.inj h2
          exact ih m' h3
