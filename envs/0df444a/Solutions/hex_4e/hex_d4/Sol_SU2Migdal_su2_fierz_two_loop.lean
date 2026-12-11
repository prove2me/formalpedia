-- Prove2me | solution 1 for SU2Migdal.su2_fierz_two_loop
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:16:26.58616+00:00
-- url     : https://prove2.me/submissions/11a59d2e-4b2f-4c63-afe4-a2d5a6ec5fcf

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (A B : Mat2) :
    let lhs := GInt.add (GInt.add (GInt.mul (Mat2.tr (Mat2.mul S1 A)) (Mat2.tr (Mat2.mul S1 B)))
                                  (GInt.mul (Mat2.tr (Mat2.mul S2 A)) (Mat2.tr (Mat2.mul S2 B))))
                        (GInt.mul (Mat2.tr (Mat2.mul S3 A)) (Mat2.tr (Mat2.mul S3 B)))
    let rhs := GInt.add (GInt.mul (GInt.ofInt (-2)) (Mat2.tr (Mat2.mul A B)))
                        (GInt.mul (Mat2.tr A) (Mat2.tr B))
    lhs = rhs := by
  rcases A with ⟨⟨a1r, a1i⟩, ⟨a2r, a2i⟩, ⟨a3r, a3i⟩, ⟨a4r, a4i⟩⟩
  rcases B with ⟨⟨b1r, b1i⟩, ⟨b2r, b2i⟩, ⟨b3r, b3i⟩, ⟨b4r, b4i⟩⟩
  dsimp only [S1, S2, S3, Mat2.mul, Mat2.tr, GInt.add, GInt.mul, GInt.ofInt]
  congr 1 <;> grind
