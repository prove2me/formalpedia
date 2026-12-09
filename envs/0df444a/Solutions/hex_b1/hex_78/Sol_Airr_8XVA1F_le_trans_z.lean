-- Prove2me | solution 1 for Airr_8XVA1F.le_trans_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:41:32.056437+00:00
-- url     : https://prove2.me/submissions/01bbb648-9380-4f64-bd2d-4ea06556a488

theorem solution {x y z : Nat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih
