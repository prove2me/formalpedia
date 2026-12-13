-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyProcessTransferPathLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:21:19.619771+00:00
-- url     : https://prove2.me/submissions/e4f922e0-6596-4a1e-8449-d85887efc87d

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P)
    (hY0 : Y 0=fun _=>0)
    (hYc : ∀ᵐ ω ∂Q,IsCadlag (fun t => Y t ω))
    (h : IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q) :
    IsLevyProcess Y Q := by
  have H (s t : ℝ≥0) : IdentDistrib (increment X s t) (increment Y s t) P Q :=
    h.comp ((measurable_pi_apply t).sub (measurable_pi_apply s))
  refine ⟨hY0,?_,?_,hYc⟩
  · intro n t ht
    let Xd (i : Fin n) := increment X (t i.castSucc) (t i.succ)
    let Yd (i : Fin n) := increment Y (t i.castSucc) (t i.succ)
    have hI (i : Fin n) : IdentDistrib (Xd i) (Yd i) P Q := H _ _
    let F (p : ℝ≥0 → ℝ) (i : Fin n) := p (t i.succ)-p (t i.castSucc)
    have hFm : Measurable F :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc))
    have hj : IdentDistrib (fun ω i => Xd i ω) (fun ω i => Yd i ω) P Q := h.comp hFm
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hI i).aemeasurable_snd)).mpr
    rw [← hj.map_eq, (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (hI i).aemeasurable_fst)).mp (hX.indep_increments n t ht)]
    exact congrArg Measure.pi (funext fun i => (hI i).map_eq)
  · intro s t
    exact ((H s (s+t)).symm.trans (hX.stationary_increments s t)).trans (H 0 t)
