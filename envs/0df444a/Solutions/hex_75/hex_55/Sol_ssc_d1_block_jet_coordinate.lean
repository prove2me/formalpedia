-- Prove2me | solution 1 for ssc_d1_block_jet_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:43.259801+00:00
-- url     : https://prove2.me/submissions/911d7188-8bb6-4012-8f7c-8ad6db1a3246

import Theorems.hex_61.hex_ad.Thm_ssc_d1_block_coordinates
namespace JetArrayProof

private theorem nth {X R : Type} [CommRing R] (read : X → R) (xs : List X) (b : ℕ) :
    (Ssc.D1.RingCode.readPolynomial read xs).coeff b=(xs[b]?.map read).getD 0 := by
  induction xs generalizing b with
  | nil => simp [Ssc.D1.RingCode.readPolynomial]
  | cons x xs ih =>
    cases b with
    | zero => simp [Ssc.D1.RingCode.readPolynomial]
    | succ b => simp [Ssc.D1.RingCode.readPolynomial,Polynomial.coeff_X_mul,ih]

end JetArrayProof

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (xs : List (Ssc.D1.SampleBlock d k p)) (b : ℕ) (j : Fin (k+1)) (i : Fin (d+1)) :
    Ssc.D1.towerCoordinate (mon.map _) (k+1) ((Ssc.D1.RingCode.readPolynomial (Ssc.D1.RingCode.decodeTower f p) xs).coeff b) j.val i.val =
      (xs[b]?.map (fun x => (x.get j).get i)).getD 0 := by
  rw [JetArrayProof.nth]
  cases h : xs[b]? with
  | none => simp [Ssc.D1.towerCoordinate]
  | some x => exact ssc_d1_block_coordinates mon d k p degree hp x j i
