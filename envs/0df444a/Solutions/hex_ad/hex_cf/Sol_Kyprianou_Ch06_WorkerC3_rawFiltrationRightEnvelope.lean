-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.rawFiltrationRightEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:28:15.38252+00:00
-- url     : https://prove2.me/submissions/ae36f6df-7144-4ed1-935a-9c8598485502

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.Topology.Bases
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- The right-continuous envelope has strict past cuts measurable
in the original filtration. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
    IsFiltration G ∧ IsRightContinuousFiltration G ∧
    (∀ t, F t ≤ G t) ∧
    ∀ (T : Omega → WithTop NNReal), IsStopTime G T →
      ∀ (A : Set Omega), @MeasurableSet Omega (InformationAtStop G T) A →
        ∀ t : NNReal, @MeasurableSet Omega (F t) (A ∩ {w | T w < (t : WithTop NNReal)}) := by
  dsimp only
  let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
  have hmono : Monotone G := by
    intro a b hab
    apply le_iInf
    intro u
    exact iInf_le (fun v : {v : NNReal // a < v} => F v.val) ⟨u.val,hab.trans_lt u.property⟩
  have hle : ∀ t, G t ≤ m := fun t =>
    (iInf_le (fun u : {u : NNReal // t < u} => F u.val) ⟨t+1,by simp⟩).trans (hF.2 (t+1))
  have hRC : IsRightContinuousFiltration G := by
    intro t
    apply le_antisymm (le_iInf fun u => hmono u.property.le)
    apply le_iInf
    intro v
    obtain ⟨u,htu,huv⟩ := exists_between v.property
    exact (iInf_le (fun q : {q : NNReal // t < q} => G q.val) ⟨u,htu⟩).trans
      (iInf_le (fun q : {q : NNReal // u < q} => F q.val) ⟨v.val,huv⟩)
  refine ⟨⟨hmono,hle⟩,hRC,fun t => le_iInf (fun u => hF.1 u.property.le),?_⟩
  intro T hT A hA t
  obtain ⟨S,hSc,hSd⟩ := exists_countable_dense NNReal
  let J := S ∩ Iio t
  letI : Countable J := (hSc.mono inter_subset_left).to_subtype
  have he : A ∩ {w | T w < (t : WithTop NNReal)} =
      ⋃ q : J, A ∩ {w | T w ≤ (q.val : WithTop NNReal)} := by
    ext w
    constructor
    · rintro ⟨hw,hlt⟩
      change T w < (t : WithTop NNReal) at hlt
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      have hst : s < t := WithTop.coe_lt_coe.mp (hs ▸ hlt)
      obtain ⟨q,hq,hqS⟩ := hSd.inter_open_nonempty (Ioo s t) isOpen_Ioo (nonempty_Ioo.mpr hst)
      refine mem_iUnion.mpr ⟨⟨q,hqS,hq.2⟩,hw,?_⟩
      change T w ≤ (q : WithTop NNReal)
      rw [← hs]
      exact WithTop.coe_le_coe.mpr hq.1.le
    · intro hw
      obtain ⟨q,hq,hTq⟩ := mem_iUnion.mp hw
      refine ⟨hq,?_⟩
      change T w < (t : WithTop NNReal)
      exact (show T w ≤ (q.val : WithTop NNReal) from hTq).trans_lt (WithTop.coe_lt_coe.mpr q.property.2)
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  have h := (WorkerC.stoppedInformationCharacterisation G T hT A).mp hA q.val
  exact (iInf_le (fun u : {u : NNReal // q.val < u} => F u.val) ⟨t,q.property.2⟩) _ h
