-- Prove2me | solution 1 for Airr_9NSB7N.my_mul_add_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:04:06.602824+00:00
-- url     : https://prove2.me/submissions/c5d978f9-897d-4c33-918d-02fe222426b4

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  have h1 : (a + b) * c = c * (a + b) := Nat.mul_comm (a + b) c
  have h2 : c * (a + b) = c * a + c * b := Nat.mul_add c a b
  have h3 : c * a = a * c := Nat.mul_comm c a
  have h4 : c * b = b * c := Nat.mul_comm c b
  exact Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg (fun x => x + c * b) h3) (congrArg (fun x => a * c + x) h4)))
