-- Prove2me | solution 1 for ssc_d1_block_tree
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:39.733171+00:00
-- url     : https://prove2.me/submissions/c7e228c3-1901-4bb1-a848-be54d25a4eac

import Theorems.hex_e7.hex_1d.Thm_ssc_d1_block_recovery
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d k : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v)))
    (schedule : ℕ → (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) → Option (Ssc.D1.CallPlacement G))
    (depth : ℕ) (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (p : ℕ) :
    Ssc.D1.blockTree mon d k low schedule depth G p=
      Ssc.D1.RingCode.encodeTower d k mon p (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f (k+1) G.value) := by
  induction G using (measure (fun G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)) => G.edges)).wf.induction generalizing depth p with
  | h G ih =>
    rw [Ssc.D1.blockTree]
    split
    · rfl
    · rename_i P chosen
      split
      · rename_i condition
        apply ssc_d1_block_recovery mon irr d k degree low coeff G P p condition.1 condition.2
        intro H smaller v pos
        rw [ih H smaller (depth+1) v]
        exact (ssc_d1_tower_array mon d k v degree pos (low v) (coeff v)).2.1 _
      · rfl
