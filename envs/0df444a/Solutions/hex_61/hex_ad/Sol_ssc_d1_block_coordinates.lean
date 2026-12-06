-- Prove2me | solution 1 for ssc_d1_block_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:09.110109+00:00
-- url     : https://prove2.me/submissions/91c30e32-4eb8-4386-b1ab-aeaf77828c96

import Definitions.hex_15.hex_fe.Def_SscArrayTree
import Theorems.hex_c6.hex_92.Thm_ssc_d1_array_basis
namespace BlockCoordinatesProof
@[simp] private theorem lookup {A : Type} {n : ℕ} (a : Fin n → A) (i : Fin n) : (Vector.ofFn a).get i=a i := by
  change (Vector.ofFn a)[i.val]=_
  simp
end BlockCoordinatesProof

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (x : Ssc.D1.SampleBlock d k p) (j : Fin (k+1)) (i : Fin (d+1)) :
    Ssc.D1.towerCoordinate (mon.map _) (k+1) (Ssc.D1.RingCode.decodeTower f p x) j.val i.val=(x.get j).get i := by
  let _ : Fact (1<2^p) := ⟨Nat.one_lt_pow hp.ne' (by decide)⟩
  let g := Ssc.D1.integralModulus f (ZMod (2^p))
  have gm : g.Monic := mon.map _
  have gd : g.natDegree=d+1 := (mon.natDegree_map _).trans degree
  let _ : Nontrivial (AdjoinRoot g) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro top
    have one := gm.eq_one_of_isUnit (Ideal.span_singleton_eq_top.mp top)
    simp [one] at gd
  let m := (Polynomial.X : Polynomial (AdjoinRoot g))^(k+1)
  let read1 := Ssc.D1.RingCode.evaluate (n:=d+1) (AdjoinRoot.of g) (AdjoinRoot.root g)
  let rows := Vector.ofFn (fun j : Fin (k+1) => read1 (x.get j))
  have val : Ssc.D1.RingCode.decodeTower f p x =
      Ssc.D1.RingCode.evaluate (AdjoinRoot.of m) (AdjoinRoot.root m) rows := by
    simp only [rows,Ssc.D1.RingCode.decodeTower,Ssc.D1.RingCode.evaluate,BlockCoordinatesProof.lookup,read1,g,m]
  have hi := (ssc_d1_array_basis g gm (d+1) gd).2 (x.get j) i
  have hj := (ssc_d1_array_basis m (Polynomial.monic_X_pow _) (k+1) (Polynomial.natDegree_X_pow _)).2 rows j
  rw [val]
  unfold Ssc.D1.towerCoordinate
  rw [hj]
  simpa only [rows,BlockCoordinatesProof.lookup,read1] using hi
