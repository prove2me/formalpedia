-- Prove2me | solution 1 for ssc_d1_leaf_block
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:11.045612+00:00
-- url     : https://prove2.me/submissions/f3f8c05e-c9a2-40a7-8d2f-c9e1d31b3bd1

import Theorems.hex_96.hex_7b.Thm_ssc_d1_leaf_fold
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_61.hex_ad.Thm_ssc_d1_block_coordinates
namespace LeafBlockProof
@[simp] private theorem lookup {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_
  simp
end LeafBlockProof

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^p)))
    (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) : Ssc.D1.leafBlock mon d k p low G =
      Ssc.D1.RingCode.encodeTower d k mon p (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f (k+1) G.value) := by
  let ops := Ssc.D1.RingCode.tower (t:=k) p low
  let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f p
  let write := Ssc.D1.RingCode.encodeTower d k mon p
  let red := Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f (k+1)
  have ⟨ok,roundTrip,_⟩ := ssc_d1_tower_array mon d k p degree hp low coeff
  have one : read (Ssc.D1.RingCode.towerScalar low 1)=1 := ((ssc_d1_block_points f d k p low).1 1).trans (map_one _)
  let result := Ssc.D1.leafBlock mon d k p low G
  have integral : read result=red G.value := by
    unfold result Ssc.D1.leafBlock
    rw [ssc_d1_leaf_fold ops read ok _ one]
    simp only [read,roundTrip,red,Ssc.D1.PortNetwork.value,Ssc.D1.vertexProduct,map_sum,map_prod,map_mul]
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro i hi
  let jt : Fin (k+1) := ⟨j,hj⟩
  let it : Fin (d+1) := ⟨i,hi⟩
  change (result.get jt).get it=((write (red G.value)).get jt).get it
  rw [←ssc_d1_block_coordinates mon d k p degree hp result jt it]
  change Ssc.D1.towerCoordinate (mon.map _) (k+1) (read result) jt.val it.val=_
  rw [integral]
  simp only [write,Ssc.D1.RingCode.encodeTower,LeafBlockProof.lookup]
