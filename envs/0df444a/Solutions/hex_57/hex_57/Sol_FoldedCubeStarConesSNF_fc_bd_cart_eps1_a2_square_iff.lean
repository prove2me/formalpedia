-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bd_cart_eps1_a2_square_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:20:29.892485+00:00
-- url     : https://prove2.me/submissions/a87c3626-cb5c-4851-8180-8bb6bea581c1

theorem solution (d m : Nat) :
    ((2 - 1) * ((d + 3) * (d + 3)) = (2 - 1) * m) ↔ m = (d + 3) * (d + 3) :=
  Iff.intro (fun h => by omega) (fun h => by omega)
