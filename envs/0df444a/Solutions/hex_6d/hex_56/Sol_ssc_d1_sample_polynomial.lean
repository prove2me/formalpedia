-- Prove2me | solution 1 for ssc_d1_sample_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:43.085969+00:00
-- url     : https://prove2.me/submissions/b8191382-b60b-460f-993a-5ccadccb054b

import Definitions.hex_86.hex_3d.Def_SscSampleValue
import Theorems.hex_86.hex_13.Thm_ssc_d1_call_reconstruction
import Theorems.hex_3e.hex_6c.Thm_ssc_d1_call_coordinate
import Theorems.hex_34.hex_5e.Thm_ssc_d1_centered_kernel
private theorem portSpec {a : ℕ} (b t : Ssc.D1.Grid a) (r : Option (Ssc.D1.Grid a)) :
    (Ssc.D1.integralPortShift b t r).map Ssc.D1.dyadicIntegers.subtype = Ssc.D1.scalarPortShift b t r := by
  classical
  have existsP : ∃ P : Polynomial Ssc.D1.dyadicIntegers, P.map Ssc.D1.dyadicIntegers.subtype = Ssc.D1.scalarPortShift b t r := by
    cases r with
    | none => exact ⟨0,by simp [Ssc.D1.scalarPortShift]⟩
    | some q => exact (ssc_d1_centered_kernel b q t).2.2.2
  dsimp [Ssc.D1.integralPortShift]
  rw [dif_pos existsP]
  exact existsP.choose_spec
private theorem deformMap {R T : Type} [CommRing R] [CommRing T] {n : ℕ} (φ : R →+* T)
    (A B : (Fin n → Bool) → R) (W : Fin n → Fin n → R) :
    φ (Ssc.D1.deformation A B W) = Ssc.D1.deformation (φ ∘ A) (φ ∘ B) (fun i j => φ (W i j)) := by
  simp [Ssc.D1.deformation,Ssc.D1.selector,apply_ite φ]

theorem solution {a M : ℕ} (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (f : Polynomial ℤ) (mon : f.Monic)
    (b : Ssc.D1.Grid a) (slot : Fin M → Fin M → Option (Ssc.D1.Grid a)) (diag : ∀ i j, slot i j=some b ↔ i=j)
    (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell) :
    let v := Ssc.D1.nodePrecision u M p
    let reduce := fun q => Ssc.D1.towerTransfer (Ssc.D1.residueHom q) f ell
    let active := (Finset.univ.erase 0).filter (fun s : Ssc.D1.Grid a => 0 < (3*M+u-1)/u*(u-Ssc.D1.gridLevel s))
    ∃ jets : Ssc.D1.Grid a → Polynomial (Ssc.D1.integralTower f ell),
      (∀ s, (jets s).natDegree≤M*(2*2^a-1) ∧ ∀ z,
        Ssc.D1.sampleValue u p ell f b slot left right s z=((jets s).map (reduce (v s))).eval z) ∧
      ∀ values : ∀ s, Polynomial (Ssc.D1.modularTower f ell (v s)),
        (∀ s∈active, values s=(jets s).map (reduce (v s))) → ∀ j i,
        Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b) (Ssc.D1.readJetResidues u M p ell mon values j i)=
          Ssc.D1.towerCoordinate (mon.map _) ell (reduce p (Finset.univ.sum (fun x => left x*right x))) j i := by
  classical
  let K := Ssc.D1.integralTower f ell
  let Q := Ssc.D1.rationalTower f ell
  let toQ := Ssc.D1.towerTransfer Ssc.D1.dyadicIntegers.subtype f ell
  have transfer := ssc_d1_call_coordinate Ssc.D1.dyadicIntegers.subtype f mon ell
  have injective : Function.Injective toQ := transfer.2.1 Subtype.coe_injective
  obtain ⟨jets,given,recover⟩ := ssc_d1_call_reconstruction u p ell hu uM f mon b slot diag left right
  refine ⟨jets,?_,recover⟩
  intro t
  refine ⟨(given t).1,?_⟩
  intro z
  let v := Ssc.D1.nodePrecision u M p t
  let reduce := Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
  let inc := algebraMap Ssc.D1.dyadicIntegers K
  let weight := fun i j => (Ssc.D1.integralPortShift b t (slot i j)).map inc
  let G := Ssc.D1.deformation (fun x => Polynomial.C (left x)) (fun x => Polynomial.C (right x)) weight
  have port (i j) : (weight i j).map toQ = (Ssc.D1.portKernel (K:=Q) b (slot i j)).comp
        ((Ssc.D1.shiftAt b t).map (algebraMap ℚ Q)) := by
    dsimp only [weight]
    rw [Polynomial.map_map,show toQ.comp inc=_ from transfer.2.2,←Polynomial.map_map,portSpec]
    cases slot i j with
    | none => simp [Ssc.D1.scalarPortShift,Ssc.D1.portKernel]
    | some q => exact Polynomial.map_comp ..
  have eq : jets t=G := by
    apply Polynomial.map_injective toQ injective
    rw [(given t).2]
    change (Polynomial.compRingHom ((Ssc.D1.shiftAt b t).map (algebraMap ℚ Q)))
      (Ssc.D1.deformation _ _ _) = (Polynomial.mapRingHom toQ) (Ssc.D1.deformation _ _ weight)
    rw [deformMap,deformMap]
    simp only [Function.comp_def,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.coe_compRingHom,
      Polynomial.C_comp,port]
    rfl
  rw [eq]
  dsimp only
  rw [Polynomial.eval_map]
  change Ssc.D1.sampleValue u p ell f b slot left right t z = (Polynomial.eval₂RingHom reduce z) G
  dsimp only [G]
  rw [deformMap]
  have comm := (ssc_d1_call_coordinate (Ssc.D1.residueHom v) f mon ell).2.2
  have localEval (i j) : (Polynomial.eval₂RingHom reduce z) (weight i j) =
      (Ssc.D1.integralPortShift b t (slot i j)).eval₂
        ((algebraMap (ZMod (2^v)) (Ssc.D1.modularTower f ell v)).comp (Ssc.D1.residueHom v)) z := by
    change ((Ssc.D1.integralPortShift b t (slot i j)).map inc).eval₂ reduce z=_
    rw [Polynomial.eval₂_map,show reduce.comp inc=_ from comm]
  simp only [Ssc.D1.sampleValue,Function.comp_def,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,localEval]
  rfl
