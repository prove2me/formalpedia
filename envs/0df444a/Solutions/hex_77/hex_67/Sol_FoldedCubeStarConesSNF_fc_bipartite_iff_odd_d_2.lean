-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_bipartite_iff_odd_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:18:22.585126+00:00
-- url     : https://prove2.me/submissions/a80bc3e5-1c06-4a14-a592-bc06e9b7048a

theorem solution (d : Nat) :
    (d % 2 = 1) ↔ ((d + 1) % 2 = 0) :=
  Iff.intro (fun h => by omega) (fun h => by omega)
