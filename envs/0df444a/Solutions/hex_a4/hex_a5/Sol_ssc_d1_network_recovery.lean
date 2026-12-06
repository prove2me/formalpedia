-- Prove2me | solution 1 for ssc_d1_network_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:30.243638+00:00
-- url     : https://prove2.me/submissions/cff51666-7eba-48a8-897c-3785a623400e

import Definitions.hex_5c.hex_c1.Def_SscPackedRecovery
import Theorems.hex_83.hex_40.Thm_ssc_d1_network_sum
import Theorems.hex_be.hex_55.Thm_ssc_d1_zero_port
import Theorems.hex_0f.hex_6f.Thm_ssc_d1_packed_recovery


theorem solution {K : Type} [Fintype K] [DecidableEq K] {a M e r l h : ℕ}
    (he : 0<e) (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (ua : u≤a) (hp : 0<p) (hell : 0<ell)
    (f : Polynomial ℤ) (mon : f.Monic) (degree : f.natDegree=e) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (place : Fin M → K × Fin (2^a)) (inj : Function.Injective place) (symbols : Fin a → K → Fin r × Fin r)
    (lv : Fin a → Fin l → Fin r) (rv : Fin a → Fin h → Fin r)
    (lp : Fin l → List (Fin M)) (rp : Fin h → List (Fin M))
    (le : Fin l → List Bool → Ssc.D1.integralTower f ell) (re : Fin h → List Bool → Ssc.D1.integralTower f ell)
    (rowPorts : ∀ (i : Fin a) v, ∀ j∈lp v, (Ssc.D1.tileGroups (symbols i) (Ssc.D1.tileAt place i.val j)).1=lv i v)
    (colPorts : ∀ (i : Fin a) v, ∀ j∈rp v, (Ssc.D1.tileGroups (symbols i) (Ssc.D1.tileAt place i.val j)).2=rv i v)
    (words : Finset (Fin e → Bool)) (enough : M*(2*2^a-1)<words.card) :
    let v : Ssc.D1.Grid a → ℕ := Ssc.D1.nodePrecision u M p
    ∃ samples : ∀ t : Ssc.D1.Grid a, Ssc.D1.modularTower f ell (v t) → Ssc.D1.modularTower f ell (v t),
      (∀ t, ¬Ssc.D1.activeShift u t → ∀ z, samples t z=0) ∧
      (∀ t (act : Ssc.D1.activeShift u t) z,
        let L := Ssc.D1.nodeLayout place symbols ua t act
        let W := Ssc.D1.portWeight (Ssc.D1.scalarToSample f ell (v t)) place t z
        let reduce := Ssc.D1.towerTransfer (Ssc.D1.residueHom (v t)) f ell
        ∃ Q : Fin M → L.Addresses → ℕ → Ssc.D1.modularTower f ell (v t),
          (∀ i T, (place i).1≠T.1 ∨ L.rowSide i≠(L.endpoints T).1 ∨ L.rowSide i=(L.endpoints T).2 → ∀ b, Q i T b=0) ∧
          samples t z=L.networkSum (v t) W Q (lv L.coord) (rv L.coord) lp rp (rowPorts L.coord) (colPorts L.coord)
            (Ssc.D1.reduceEntry reduce le) (Ssc.D1.reduceEntry reduce re)) ∧
      ∀ j i, Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep (Ssc.D1.packetCenter a))
        (Ssc.D1.readJetResidues u M p ell mon (fun t => Ssc.D1.sampleInterpolant words f ell (v t) (samples t)) j i) =
        Ssc.D1.towerCoordinate (mon.map _) ell (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell
          (Finset.univ.sum (fun x => Ssc.D1.vertexProduct lp le x*Ssc.D1.vertexProduct rp re x))) j i := by
  obtain ⟨samples,inactive,active,restore⟩ := ssc_d1_packed_recovery he u p ell hu uM ua hp hell f mon degree irr
    place inj symbols lv rv lp rp le re rowPorts colPorts words enough
  refine ⟨samples,inactive,?_,restore⟩
  intro t act z
  let L := Ssc.D1.nodeLayout place symbols ua t act
  let v := Ssc.D1.nodePrecision u M p t
  let φ := Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
  let hom := Ssc.D1.scalarToSample f ell v
  let W := Ssc.D1.portWeight hom place t z
  obtain ⟨Q,support,eq⟩ := active t act z
  refine ⟨Q,support,eq.trans ?_⟩
  exact ssc_d1_network_sum L inj v W Q (ssc_d1_zero_port hom place t z)
    (fun e T diff => support e T (Or.inl diff)) (lv L.coord) (rv L.coord) lp rp (rowPorts L.coord) (colPorts L.coord)
    (Ssc.D1.reduceEntry φ le) (Ssc.D1.reduceEntry φ re)
