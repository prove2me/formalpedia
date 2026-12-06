-- Prove2me | solution 1 for ssc_d1_finite_tree
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:39.742087+00:00
-- url     : https://prove2.me/submissions/06ba1f23-af36-41f5-aa06-cc2586de1aa6

import Theorems.hex_6a.hex_b8.Thm_ssc_d1_leaf_block
import Theorems.hex_e7.hex_1d.Thm_ssc_d1_block_recovery
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d k : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v)))
    (s depth : ℕ) (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (p : ℕ) (hp : 0<p) :
    Ssc.D1.finiteTree mon d k low s depth G p =
      Ssc.D1.RingCode.encodeTower d k mon p (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f (k+1) G.value) := by
  induction G using (measure (fun G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)) => G.edges)).wf.induction generalizing depth p with
  | h G ih =>
    rw [Ssc.D1.finiteTree]
    split
    · exact ssc_d1_leaf_block mon d k p degree hp (low p) (coeff p) G
    · rename_i P ran
      split
      · rename_i conditions
        apply ssc_d1_block_recovery mon irr d k degree low coeff G P p hp conditions.2
        intro H smaller v positive
        rw [ih H smaller (depth+1) v positive]
        exact (ssc_d1_tower_array mon d k v degree positive (low v) (coeff v)).2.1 _
      · exact ssc_d1_leaf_block mon d k p degree hp (low p) (coeff p) G
