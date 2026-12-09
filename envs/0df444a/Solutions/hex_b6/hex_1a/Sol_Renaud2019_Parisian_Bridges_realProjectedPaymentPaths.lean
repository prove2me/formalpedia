-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.realProjectedPaymentPaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:57.794135+00:00
-- url     : https://prove2.me/submissions/fda645d9-ee65-4436-ae77-d52b7172b6b5

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    let X (s : ℝ) := L.X s.toNNReal ω
    let d (s : ℝ) := D s.toNNReal ω
    let r (s : ℝ) := rightLimit D s.toNNReal ω
    Measurable X ∧ Monotone d ∧ Measurable r ∧
      (∀ s ≥ 0, ContinuousWithinAt X (Ici s) s) ∧
      (∀ s > 0, Tendsto d (𝓝[<] s) (𝓝 (d s))) ∧
      (∀ s ≥ 0, Tendsto d (𝓝[>] s) (𝓝 (r s))) := by
  dsimp only
  let X (s : ℝ) := L.X s.toNNReal ω
  let d (s : ℝ) := D s.toNNReal ω
  let r (s : ℝ) := rightLimit D s.toNNReal ω
  have hmX : Measurable X := (chat04_levy_joint_time_state_measurable L).comp
    (measurable_real_toNNReal.prodMk measurable_const)
  have hmono := hD.2.1 ω
  have hR (t : ℝ≥0) : Function.rightLim (fun u => D u ω) t = rightLimit D t ω := by
    rw [hmono.rightLim_eq_sInf (x := t)]
    unfold rightLimit
    change sInf (_ '' Ioi t) = sInf (range fun y : Ioi t => D y ω)
    congr 1
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,y.2,rfl⟩
  have hmr : Measurable r := by
    rw [show r = (Function.rightLim (fun u => D u ω)) ∘ Real.toNNReal from
      funext (fun z => (hR z.toNNReal).symm)]
    exact hmono.rightLim.measurable.comp measurable_real_toNNReal
  refine ⟨hmX,hmono.comp (fun a b h => Real.toNNReal_mono h),hmr,?_,?_,?_⟩
  · intro s hs
    have H : MapsTo (fun t : ℝ => t.toNNReal) (Ici s) (Ici s.toNNReal) :=
      fun t ht => Real.toNNReal_mono (mem_Ici.mp ht)
    exact (L.rightCont ω s.toNNReal).comp (f := Real.toNNReal) (x := s)
      continuous_real_toNNReal.continuousWithinAt H
  · intro s hs
    have hmap : Tendsto Real.toNNReal (𝓝[<] s) (𝓝[<] s.toNNReal) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.toNNReal_lt_toNNReal_iff hs).mpr ht
    exact ((hD.2.2.1 ω s.toNNReal).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)).comp hmap
  · intro s hs
    have hmap : Tendsto Real.toNNReal (𝓝[>] s) (𝓝[>] s.toNNReal) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.toNNReal_lt_toNNReal_iff (hs.trans_lt ht)).mpr ht
    rw [← hR]
    exact (hmono.tendsto_rightLim _).comp hmap
