-- Prove2me | solution 1 for ssc_d1_physical_grid_return
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:22.912241+00:00
-- url     : https://prove2.me/submissions/2c770263-b5af-4fde-93e4-a233b4ec8609

import Definitions.hex_44.hex_37.Def_SscGridReference
import Theorems.hex_87.hex_f8.Thm_ssc_d1_recombine_sample_tape
import Theorems.hex_e7.hex_1d.Thm_ssc_d1_block_recovery
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array

open Ssc Ssc.D1

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    {d k : ℕ} (dim : f.natDegree=d+1) (w : Fin (d+1)→Bool)
    (coef : ∀v (j : Fin (d+1)),(RingCode.bitVector (p:=v) w).get j=(f.coeff j.val:ZMod (2^v)))
    (G : PortNetwork (integralTower f (k+1))) (P : CallPlacement G) (p : ℕ) (hp : 0<p)
    (enough : G.edges*(2*2^P.a-1)<2^(d+1)) :
    let low := fun v=>RingCode.bitVector (p:=v) w
    let child := fun (H : PortNetwork (integralTower f (k+1))) (_ : H.edges<G.edges) v=>
      RingCode.encodeTower d k mon v (towerTransfer (residueHom v) f (k+1) H.value)
    let v := nodePrecision P.u G.edges p (a:=P.a)
    ∀ raw : ℕ→ℕ→List Bool,(∀(t : Grid P.a) z,raw t.val (WordOrder.rank z)=
      (TapeCodec.block d k (v t)).write (P.blockSample mon low p child t z)) →
    SampleCache.recover (2^(P.a+1)) (packetCenter P.a).val P.u ((3*G.edges+P.u-1)/P.u) p (k+1) (List.ofFn w)
      (GridReference.table (d+1) (k+1) (2^(P.a+1)) (2^(d+1)) (fun i=>v (i:Grid P.a)) raw)=
      (TapeCodec.block d k p).write (RingCode.encodeTower d k mon p (towerTransfer (residueHom p) f (k+1) G.value)) := by
  intro low child v raw sampled
  have pos (t : Grid P.a) : 0<v t := by dsimp [v,nodePrecision]; omega
  have correct (H : PortNetwork (integralTower f (k+1))) (small : H.edges<G.edges) (v : ℕ) (pos : 0<v) :
      RingCode.decodeTower f v (child H small v)=towerTransfer (residueHom v) f (k+1) H.value :=
    (ssc_d1_tower_array mon d k v dim pos (low v) (coef v)).2.1 _
  rw [GridReference.packedGrid w v pos _ raw sampled]
  exact (ssc_d1_recombine_sample_tape mon irr dim w coef G P p hp enough child correct).trans
    (congrArg (TapeCodec.block d k p).write (ssc_d1_block_recovery mon irr d k dim low coef G P p hp enough child correct))
