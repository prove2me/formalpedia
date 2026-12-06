-- Prove2me | solution 1 for ssc_d1_recombine_sample_tape
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:27.863167+00:00
-- url     : https://prove2.me/submissions/17b8e876-824a-4ccd-8fa8-73bc2f7f4009

import Definitions.hex_5b.hex_0d.Def_SscSampleCache
import Theorems.hex_a6.hex_a2.Thm_ssc_d1_packed_interpolant
import Theorems.hex_01.hex_a2.Thm_ssc_d1_block_sample
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_3f.hex_a6.Thm_ssc_d1_packed_kernel
import Theorems.hex_6d.hex_56.Thm_ssc_d1_sample_polynomial
import Theorems.hex_41.hex_3f.Thm_ssc_d1_rational_recovery
import Theorems.hex_6b.hex_f9.Thm_ssc_d1_hermite_origin
import Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction
import Theorems.hex_d6.hex_6c.Thm_ssc_d1_fraction_operations

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

private theorem rowComputed {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    {d k v : ℕ} (pos : 0<v) (dim : f.natDegree=d+1) (w : Fin (d+1)→Bool)
    (coef : ∀j : Fin (d+1),(RingCode.bitVector (p:=v) w).get j=(f.coeff j.val:ZMod (2^v)))
    (val : (Fin (d+1)→Bool)→SampleBlock d k v) (F : Polynomial (modularTower f (k+1) v)) (bound : F.natDegree<2^(d+1))
    (ev : ∀z,RingCode.decodeTower f v (val z)=F.eval (samplePoint f (k+1) v z)) :
    InterpolantTape.compute (List.ofFn w) v (k+1) (SampleCache.pairs w val)=
      (RingCode.towerInterpolant (RingCode.bitVector w) val).flatMap (TapeCodec.block d k v).write := by
  cases v with
  | zero => omega
  | succ p =>
    let low := RingCode.bitVector (p:=p+1) w
    let raw := SampleCache.pairs w val
    have fields := InterpolantTape.fields w val
    exact ssc_d1_packed_interpolant mon irr d k p dim low coef val F bound ev
      (InterpolantTape.bank (List.ofFn w) (p+1) (k+1) raw) (InterpolantTape.params w raw) fields.1 fields.2.1
      fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2.1 fields.2.2.2.2.2

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    {d k : ℕ} (dim : f.natDegree=d+1) (w : Fin (d+1)→Bool)
    (coef : ∀v (j : Fin (d+1)),(RingCode.bitVector (p:=v) w).get j=(f.coeff j.val:ZMod (2^v)))
    (G : PortNetwork (integralTower f (k+1))) (P : CallPlacement G) (p : ℕ) (hp : 0<p)
    (enough : G.edges*(2*2^P.a-1)<2^(d+1))
    (child : ∀H : PortNetwork (integralTower f (k+1)),H.edges<G.edges→(v : ℕ)→SampleBlock d k v)
    (correct : ∀H smaller v,0<v→RingCode.decodeTower f v (child H smaller v)=towerTransfer (residueHom v) f (k+1) H.value) :
    let low := fun v=>RingCode.bitVector (p:=v) w
    let c := packetCenter P.a
    let h := (3*G.edges+P.u-1)/P.u
    let samples := P.blockSample mon low p child
    SampleCache.recover (2^(P.a+1)) c.val P.u h p (k+1) (List.ofFn w) (SampleCache.payload w samples)=
      (TapeCodec.block d k p).write (P.blockRecover mon low p child) := by
  classical
  let low := fun v=>RingCode.bitVector (p:=v) w
  let c := packetCenter P.a
  let h := (3*G.edges+P.u-1)/P.u
  let v := nodePrecision P.u G.edges p (a:=P.a)
  let samples := P.blockSample mon low p child
  let js := P.blockJets mon low p child
  let A := vertexProduct G.leftPort G.leftEntry
  let B := vertexProduct G.rightPort G.rightEntry
  obtain ⟨jets,spec,_⟩ := ssc_d1_sample_polynomial P.u p (k+1) P.positive P.width f mon c (packedPort P.place)
    (ssc_d1_packed_kernel P.place P.injective).2.2 A B
  have rows (t : Grid P.a) : InterpolantTape.compute (List.ofFn w) (v t) (k+1) (SampleCache.pairs w (samples t))=
      (js t).flatMap (TapeCodec.block d k (v t)).write := by
    have vp : 0<v t := by dsimp [v,nodePrecision]; omega
    by_cases live : activeShift P.u t
    · let F := (jets t).map (towerTransfer (residueHom (v t)) f (k+1))
      apply rowComputed mon irr vp dim w (coef _) (samples t) F ((Polynomial.natDegree_map_le ..).trans_lt ((spec t).1.trans_lt enough))
      intro z
      exact (ssc_d1_block_sample mon d k dim low coef G P p hp child correct t live z).trans ((spec t).2 _)
    · apply rowComputed mon irr vp dim w (coef _) (samples t) 0 (by simp)
      intro z
      have zero := (ssc_d1_tower_array mon d k (v t) dim vp (low _) (coef _)).1.1
      simpa only [samples,CallPlacement.blockSample,dif_neg live,Polynomial.eval_zero] using zero
  have table := SampleCache.exactTable w samples js rows
  let alg : JetProduct.Sound := fun x y D E=>⟨(ssc_d1_fraction_operations x y D E).2.1,(ssc_d1_fraction_operations x y D E).2.2.2⟩
  let add : JetUnits.Sound := fun x y D=>⟨(ssc_d1_fraction_operations x y D D).1,(ssc_d1_fraction_operations x y D D).2.2.1⟩
  have real := HermiteBlock.correct ssc_d1_grid_fraction alg add ssc_d1_hermite_origin c P.u G.edges p js
  change HermiteBlock.block _ _ _ _ _ (List.ofFn w).length _ (SampleCache.interpolate _ _ _ (SampleCache.payload w samples))=_
  rw [table,List.length_ofFn]
  exact real.trans (by simp only [ssc_d1_rational_recovery,CallPlacement.blockRecover,JetCoordinateTape.coord,c,js,low])
