-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.finiteObservationContactStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:18:09.479495+00:00
-- url     : https://prove2.me/submissions/8d60d11d-e89a-4ac9-990c-33ca9a33ba2e

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.Data.Finset.Lattice.Fold
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The first eligible observation in a finite deterministic grid is a
genuine stopping time in the raw filtration. A further adapted test at
the selected observation gives an event in its stopped information. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (G : Finset NNReal) (E A : NNReal → Set Omega)
    (hE : ∀ t, @MeasurableSet Omega (F t) (E t))
    (hA : ∀ t, @MeasurableSet Omega (F t) (A t)) :
    let R : Omega → WithTop NNReal := fun w =>
      G.inf (fun t => @ite (WithTop NNReal) (w ∈ E t) (Classical.propDecidable _) (t : WithTop NNReal) ⊤)
    IsStopTime F R ∧
      (∀ w, R w ≠ ⊤ → ∃ t ∈ G, R w = (t : WithTop NNReal) ∧ w ∈ E t) ∧
      (∀ w t, t ∈ G → w ∈ E t → R w ≤ (t : WithTop NNReal)) ∧
      @MeasurableSet Omega (InformationAtStop F R)
        {w | ∃ t ∈ G, R w = (t : WithTop NNReal) ∧ w ∈ A t} := by
  classical
  dsimp only
  let R : Omega → WithTop NNReal := fun w =>
    G.inf (fun t => @ite (WithTop NNReal) (w ∈ E t) (Classical.propDecidable _) (t : WithTop NNReal) ⊤)
  have hle (w : Omega) (t : NNReal) (ht : t ∈ G) (he : w ∈ E t) :
      R w ≤ (t : WithTop NNReal) := by
    have h := Finset.inf_le (f := fun v => if w ∈ E v then (v : WithTop NNReal) else ⊤) ht
    simpa [R,he] using h
  have hcut (w : Omega) (t : NNReal) :
      R w ≤ (t : WithTop NNReal) ↔ ∃ v ∈ G, v ≤ t ∧ w ∈ E v := by
    constructor
    · intro hw
      obtain ⟨v,hv,hvt⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top t)).mp hw
      by_cases he : w ∈ E v
      · exact ⟨v,hv,WithTop.coe_le_coe.mp (by simpa [he] using hvt),he⟩
      · exfalso
        exact (not_le_of_gt (WithTop.coe_lt_top t)) (by simpa [he] using hvt)
    · rintro ⟨v,hv,hvt,he⟩
      exact (hle w v hv he).trans (WithTop.coe_le_coe.mpr hvt)
  have hStop : IsStopTime F R := by
    intro t
    letI : MeasurableSpace Omega := F t
    have he : {w | R w ≤ (t : WithTop NNReal)} =
        ⋃ v : {v : NNReal // v ∈ G ∧ v ≤ t}, E v.val := by
      ext w
      constructor
      · intro hw
        obtain ⟨v,hv,hvt,he⟩ := (hcut w t).mp hw
        exact mem_iUnion.mpr ⟨⟨v,hv,hvt⟩,he⟩
      · intro hw
        obtain ⟨v,hv⟩ := mem_iUnion.mp hw
        exact (hcut w t).mpr ⟨v.val,v.property.1,v.property.2,hv⟩
    rw [he]
    have hcount : {v : NNReal | v ∈ G ∧ v ≤ t}.Countable :=
      G.countable_toSet.mono (fun _ hv => hv.1)
    letI : Countable {v : NNReal // v ∈ G ∧ v ≤ t} := hcount.to_subtype
    exact MeasurableSet.iUnion (fun v => hF.1 v.property.2 _ (hE v.val))
  have hAtt (w : Omega) (hw : R w ≠ ⊤) :
      ∃ t ∈ G, R w = (t : WithTop NNReal) ∧ w ∈ E t := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hw
    obtain ⟨v,hv,hvu,he⟩ := (hcut w u).mp (by rw [← hu])
    have h1 : R w ≤ (v : WithTop NNReal) := hle w v hv he
    have h2 : (v : WithTop NNReal) ≤ R w := by rw [← hu]; exact WithTop.coe_le_coe.mpr hvu
    exact ⟨v,hv,le_antisymm h1 h2,he⟩
  refine ⟨hStop,hAtt,hle,?_⟩
  have hEq (t : NNReal) (ht : t ∈ G) :
      @MeasurableSet Omega (F t) {w | R w = (t : WithTop NNReal)} := by
    letI : MeasurableSpace Omega := F t
    have he : {w | R w = (t : WithTop NNReal)} =
        E t ∩ (⋃ v : {v : NNReal // v ∈ G ∧ v < t}, E v.val)ᶜ := by
      ext w
      constructor
      · intro hw
        have hn : R w ≠ ⊤ := by rw [hw]; exact WithTop.coe_ne_top
        obtain ⟨v,hv,hve,hEw⟩ := hAtt w hn
        have hvt : v = t := WithTop.coe_injective (hve.symm.trans hw)
        subst v
        refine ⟨hEw,?_⟩
        intro hU
        obtain ⟨u,hu⟩ := mem_iUnion.mp hU
        have hh := hle w u.val u.property.1 hu
        rw [hw] at hh
        exact (not_le_of_gt u.property.2) (WithTop.coe_le_coe.mp hh)
      · rintro ⟨hEt,hno⟩
        have hlt := hle w t ht hEt
        have hn : R w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hlt
        obtain ⟨v,hv,hve,hEw⟩ := hAtt w hn
        have hvle : v ≤ t := WithTop.coe_le_coe.mp (hve ▸ hlt)
        have htv : t ≤ v := by
          by_contra! hvt
          exact hno (mem_iUnion.mpr ⟨⟨v,hv,hvt⟩,hEw⟩)
        change R w = (t : WithTop NNReal)
        rw [hve,le_antisymm hvle htv]
    rw [he]
    have hc : {v : NNReal | v ∈ G ∧ v < t}.Countable :=
      G.countable_toSet.mono (fun _ hv => hv.1)
    letI : Countable {v : NNReal // v ∈ G ∧ v < t} := hc.to_subtype
    exact (hE t).inter (MeasurableSet.iUnion (fun v : {v : NNReal // v ∈ G ∧ v < t} => hF.1 v.property.2.le _ (hE v.val))).compl
  apply MeasurableSpace.measurableSet_generateFrom
  intro u
  letI : MeasurableSpace Omega := F u
  have he : {w | ∃ t ∈ G, R w = (t : WithTop NNReal) ∧ w ∈ A t} ∩
      {w | R w ≤ (u : WithTop NNReal)} =
      ⋃ v : {v : NNReal // v ∈ G ∧ v ≤ u},
        {w | R w = (v.val : WithTop NNReal)} ∩ A v.val := by
    ext w
    constructor
    · rintro ⟨⟨t,ht,heq,ha⟩,hle⟩
      have htu : t ≤ u := WithTop.coe_le_coe.mp (heq ▸ hle)
      exact mem_iUnion.mpr ⟨⟨t,ht,htu⟩,heq,ha⟩
    · intro hw
      obtain ⟨v,heq,ha⟩ := mem_iUnion.mp hw
      change R w = (v.val : WithTop NNReal) at heq
      refine ⟨⟨v.val,v.property.1,heq,ha⟩,?_⟩
      change R w ≤ (u : WithTop NNReal)
      rw [heq]
      exact WithTop.coe_le_coe.mpr v.property.2
  rw [he]
  have hc : {v : NNReal | v ∈ G ∧ v ≤ u}.Countable :=
    G.countable_toSet.mono (fun _ hv => hv.1)
  letI : Countable {v : NNReal // v ∈ G ∧ v ≤ u} := hc.to_subtype
  exact MeasurableSet.iUnion (fun v => hF.1 v.property.2 _ ((hEq v.val v.property.1).inter (hA v.val)))
