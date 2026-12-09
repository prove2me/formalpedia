-- Prove2me | solution 1 for JoinMultipartiteSNFCore.classical_even_wheel_gcd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:06.32075+00:00
-- url     : https://prove2.me/submissions/0ba79c71-78b8-4622-aaf1-28b5e5a67ac3


theorem solution (s : Nat) :
    Nat.gcd s (1 - 1) = s := by
  intros
  first | omega | decide | simp | (simp; omega) | grind
#print axioms solution
