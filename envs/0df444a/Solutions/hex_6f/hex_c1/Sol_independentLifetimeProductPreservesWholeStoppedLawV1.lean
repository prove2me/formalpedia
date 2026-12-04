-- Prove2me | solution 1 for independentLifetimeProductPreservesWholeStoppedLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:35:59.269569+00:00
-- url     : https://prove2.me/submissions/4f828e0f-a29c-4ec7-af9a-cc8a5b87acf0

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
open Set Filter MeasureTheory ProbabilityTheory
set_option autoImplicit false

/-- A whole-path law can be replaced before applying any measurable
censoring transform by giving the replacement process an independent
copy of the lifetime law. -/
theorem solution
    {Ω Γ Path Life W : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace Path] [MeasurableSpace Life] [MeasurableSpace W]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : Ω → Path) (y : Γ → Path) (L : Ω → Life)
    (hx : Measurable x) (hy : Measurable y) (hL : Measurable L)
    (hInd : IndepFun L x P) (hLaw : P.map x = Q.map y)
    (f : Path × Life → W) (hf : Measurable f) :
    P.map (fun w => f (x w,L w)) =
      (Q.prod (P.map L)).map (fun z => f (y z.1,z.2)) := by
  let m := P.map L
  letI : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    simp [m,Measure.map_apply hL MeasurableSet.univ]
  let yPair : Γ × Life → Path × Life := Prod.map y id
  have hmy : Measurable yPair := by
    change Measurable (fun z : Γ × Life => (y z.1,z.2))
    exact (hy.comp measurable_fst).prodMk measurable_snd
  change P.map (f ∘ fun w => (x w,L w)) = (Q.prod m).map (f ∘ yPair)
  rw [← Measure.map_map hf (hx.prodMk hL),← Measure.map_map hf hmy]
  have hLeft : Measure.map (fun w => (x w,L w)) P = (P.map x).prod m :=
    hInd.symm.map_prod_eq_prod_map_map hx.aemeasurable hL.aemeasurable
  have hRight : Measure.map yPair (Q.prod m) = (Q.map y).prod m := by
    change Measure.map (Prod.map y (id:Life → Life)) (Q.prod m) = _
    rw [← Measure.map_prod_map Q m hy measurable_id,Measure.map_id]
  rw [hLeft,hRight,hLaw]
