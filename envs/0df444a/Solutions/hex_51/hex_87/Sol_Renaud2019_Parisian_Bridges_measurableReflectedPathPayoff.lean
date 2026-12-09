-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.measurableReflectedPathPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:21.630882+00:00
-- url     : https://prove2.me/submissions/569405d2-cdcb-4023-a9e3-57e129f5bea0

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Theorems.hex_ef.hex_a4.Thm_Renaud2019_Parisian_Bridges_dyadicStrictPassage
import Theorems.hex_06.hex_1c.Thm_Renaud2019_Parisian_Bridges_measurableCompactPathSup
import Theorems.hex_c4.hex_ac.Thm_Renaud2019_Parisian_Bridges_measurableENNRealExtendSubtype
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

/-- The exponentially weighted occupation payoff of a reflected path until
its original (unreflected) strict record clock. Measurability is secured on
all coordinate paths by extending the functional from the subtype of bounded
right-continuous paths; it is not assumed that the subtype is measurable. -/
theorem solution (p q b a : ℝ) :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, BddAbove (range (fun s : Icc (0 : ℝ≥0) t => f s.1))) →
        let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)
        G f = if T = ⊤ then 0 else
          ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
            {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧
              b+f s.toNNReal-(⨆ u : Icc (0 : ℝ≥0) s.toNNReal, f u.1) < 0}).toReal)) := by
  obtain ⟨e,he,hE⟩ := Bridges.measurablePathEvaluation
  obtain ⟨τ,hτ,hT⟩ := Bridges.dyadicStrictPassage
  let C : Set (ℝ≥0 → ℝ) := {f | (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    (∀ t, BddAbove (range (fun s : Icc (0 : ℝ≥0) t => f s.1)))}
  let X (t : ℝ≥0) (f : C) := f.1 t
  let M (t : ℝ≥0) (f : C) := ⨆ s : Icc (0 : ℝ≥0) t, f.1 s.1
  let T (f : C) := τ (a,f.1)
  have heX (z : ℝ≥0 × C) : X z.1 z.2 = e (z.1,z.2.1) := (hE z.2.1 z.2.2.1 z.1).symm
  have hX : Measurable (Function.uncurry X) := by
    change Measurable (fun z : ℝ≥0 × C => X z.1 z.2)
    simp_rw [heX]
    exact he.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hM : Measurable (Function.uncurry M) := Bridges.measurableCompactPathSup X hX
    (fun f => f.2.1) (fun f => f.2.2)
  have hTm : Measurable T := hτ.comp (measurable_const.prodMk measurable_subtype_coe)
  let R : Set (C × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (T z.1).toReal ∧ b+X z.2.toNNReal z.1-M z.2.toNNReal z.1 < 0}
  let O (f : C) := volume (Prod.mk f ⁻¹' R)
  have hmR : MeasurableSet R := by
    let k (z : C × ℝ) := (z.2.toNNReal,z.1)
    have hk : Measurable k := (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
    exact (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd (hTm.ennreal_toReal.comp measurable_fst)).inter
      (measurableSet_lt ((measurable_const.add (hX.comp hk)).sub (hM.comp hk)) measurable_const))
  have hmO : Measurable O := measurable_measure_prodMk_left hmR
  let Rw (f : C) : ℝ≥0∞ := if T f = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (-q*(T f).toReal-p*(O f).toReal))
  have hRm : Measurable Rw := Measurable.ite (measurableSet_eq_fun hTm measurable_const) measurable_const
    (((measurable_const.mul hTm.ennreal_toReal).sub (measurable_const.mul hmO.ennreal_toReal)).exp.ennreal_ofReal)
  obtain ⟨G,hG,hGe⟩ := Bridges.measurableENNRealExtendSubtype C Rw hRm
  refine ⟨G,hG,?_⟩
  intro f hf hBd
  let z : C := ⟨f,hf,hBd⟩
  have hTz : T z = ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞) := hT f hf a
  have hOz : O z = volume {s : ℝ | 0 < s ∧ s ≤ (T z).toReal ∧
      b+f s.toNNReal-(⨆ u : Icc (0 : ℝ≥0) s.toNNReal, f u.1) < 0} := by
    rfl
  dsimp only
  rw [hGe z]
  simp only [Rw,hOz,hTz]
