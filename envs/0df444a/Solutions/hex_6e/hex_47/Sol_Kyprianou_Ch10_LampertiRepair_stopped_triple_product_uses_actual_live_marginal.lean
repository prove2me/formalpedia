-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.stopped_triple_product_uses_actual_live_marginal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:19:13.978353+00:00
-- url     : https://prove2.me/submissions/d2daa59b-4e01-4bc9-94fe-de7917aece45

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
set_option autoImplicit false

theorem solution {Ω S V U : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] [MeasurableSpace U]
    (P : Measure Ω) [IsFiniteMeasure P] (M : Measure S)
    (Q : Measure V) [IsProbabilityMeasure Q] (E : Measure U) [IsProbabilityMeasure E]
    (H : Ω → S) (W : Ω → V) (K : Ω → U)
    (hH : Measurable H) (hW : Measurable W) (hK : Measurable K)
    (hLaw : P.map (fun w => ((H w,W w),K w)) = ((M.prod Q).prod E)) :
    P.map (fun w => (H w,(W w,K w))) = (P.map H).prod (Q.prod E) := by
  let G := fun w => ((H w,W w),K w)
  have hg : Measurable G := (hH.prodMk hW).prodMk hK
  have hm : M Set.univ = P Set.univ := by
    have H' := congrArg (fun P : Measure ((S × V) × U) => P Set.univ) hLaw
    calc
      M Set.univ = ((M.prod Q).prod E) Set.univ := by
        rw [show (Set.univ : Set ((S × V) × U)) = Set.univ ×ˢ Set.univ by simp,
          Measure.prod_prod, show (Set.univ : Set (S × V)) = Set.univ ×ˢ Set.univ by simp,
          Measure.prod_prod,show Q Set.univ = 1 from measure_univ,
          show E Set.univ = 1 from measure_univ,mul_one,mul_one]
      _ = P Set.univ := by
        change (P.map G) Set.univ = ((M.prod Q).prod E) Set.univ at H'
        simpa only [Measure.map_apply hg MeasurableSet.univ,Set.preimage_univ] using H'.symm
  letI : IsFiniteMeasure M := ⟨hm.symm ▸ measure_lt_top P Set.univ⟩
  have hAssoc : P.map (fun w => (H w,(W w,K w))) = M.prod (Q.prod E) := by
    change P.map ((MeasurableEquiv.prodAssoc : (S × V) × U ≃ᵐ S × V × U) ∘ G) = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable hg,show P.map G = _ from hLaw,
      Measure.prodAssoc_prod]
  have hMarg : P.map H = M := by
    have H' := congrArg (fun Z : Measure (S × (V × U)) => Z.map Prod.fst) hAssoc
    have hmk : Measurable (fun w => (H w,(W w,K w))) := hH.prodMk (hW.prodMk hK)
    rw [Measure.map_map measurable_fst hmk,Measure.map_fst_prod,measure_univ,one_smul] at H'
    exact H'
  rw [hAssoc,hMarg]
