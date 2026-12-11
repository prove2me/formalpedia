-- Prove2me | solution 1 for Mata2024.Bridges.rawHazardRegulatorCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:18.266074+00:00
-- url     : https://prove2.me/submissions/8b2ecd44-d33a-4820-9613-86b87fd28e6e

import Theorems.hex_23.hex_de.Thm_Mata2024_Bridges_rawHazardDiscountEvaluation
import Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
import Theorems.hex_64.hex_96.Thm_Mata2024_Bridges_pathMeasureSupportNonnegative
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (k A : ℝ≥0×U → ℝ) (hk : Measurable k) (hmA : Measurable A)
    (a b : ℝ) (ha : 0 < a) (hK : ∀ z, a ≤ k z ∧ k z ≤ b) :
    let D (t : ℝ) (u : U) := Real.exp (-(∫ s in (0:ℝ)..(t.toNNReal:ℝ),k (s.toNNReal,u)))
    ∃ G : U → ℝ≥0∞, Measurable G ∧
      ∀ u : U, Monotone (fun t => A (t,u)) → 0 ≤ A (0,u) →
        (∀ t, ContinuousWithinAt (fun s => A (s,u)) (Ici t) t) →
        G u = ∫⁻ t, ENNReal.ofReal (D t u) ∂pathMeasure (fun s => A (s,u)) := by
  dsimp only
  let D (t : ℝ) (u : U) := Real.exp (-(∫ s in (0:ℝ)..(t.toNNReal:ℝ),k (s.toNNReal,u)))
  let H (z : U×ℝ) := ENNReal.ofReal (k (z.2.toNNReal,z.1)*D z.2 z.1)*ENNReal.ofReal (A (z.2.toNNReal,z.1))
  have hmX : Measurable (fun z : U×ℝ => (z.2.toNNReal,z.1)) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have hmD : Measurable (fun z : U×ℝ => D z.2 z.1) :=
    (Mata2024.Bridges.rawHazardDiscountEvaluation k hk).comp hmX
  have hmH : Measurable H := (ENNReal.measurable_ofReal.comp ((hk.comp hmX).mul hmD)).mul
    (ENNReal.measurable_ofReal.comp (hmA.comp hmX))
  let G (u : U) := ∫⁻ t in Ici (0:ℝ),H (u,t)
  refine ⟨G,hmH.lintegral_prod_right',?_⟩
  intro u hA hA0 hAc
  let K (s : ℝ) := k (s.toNNReal,u)
  let d (s : ℝ) := Real.exp (-(∫ v in (0:ℝ)..s,K v))
  have hmK : Measurable K := hk.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hkB (s : ℝ) : a ≤ K s ∧ K s ≤ b := hK _
  have hloc : LocallyIntegrable K volume := by
    apply locallyIntegrable_iff.mpr
    intro I hI
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hI.measure_lt_top⟩
    exact Integrable.of_bound hmK.aestronglyMeasurable b (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hkB t).1)]
      exact (hkB t).2)
  have hd := Mata2024.Bridges.discountStieltjes K hmK hloc a b ha hkB (fun t => A (t,u)) hA hA0 hAc
  have he (t : ℝ) (ht : 0 ≤ t) : D t u = d t := by simp only [D,d,K,Real.coe_toNNReal _ ht]
  calc
    G u = ∫⁻ t in Ici (0:ℝ),ENNReal.ofReal (K t*d t)*ENNReal.ofReal (A (t.toNNReal,u)) := by
      apply setLIntegral_congr_fun measurableSet_Ici
      intro t ht
      change ENNReal.ofReal (K t*D t u)*_ = _
      rw [he t ht]
    _ = ∫⁻ t,ENNReal.ofReal (d t) ∂pathMeasure (fun s => A (s,u)) := hd.symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [(Mata2024.Bridges.pathMeasureSupportNonnegative
        (fun s => A (s,u)) hA hA0 hAc).1] with t ht
      exact congrArg ENNReal.ofReal (he t ht).symm
