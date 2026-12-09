-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.postPaymentPredictableReserve
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:23.131439+00:00
-- url     : https://prove2.me/submissions/eb30ec03-6104-4161-b264-394fa42cc034

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) (ht : 0 < t) :
    Function.leftLim (fun s => x + L.X s ω-rightLimit D s ω) t =
      x + Function.leftLim (fun s => L.X s ω) t-D t ω := by
  letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hdmono := hD.2.1 ω
  have hleft : Tendsto (fun s => D s ω) (𝓝[<] t) (𝓝 (D t ω)) :=
    (hD.2.2.1 ω t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hR : Tendsto (fun s => rightLimit D s ω) (𝓝[<] t) (𝓝 (D t ω)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds
      (Eventually.of_forall (fun s => ?_)) ?_
    · exact le_csInf (Set.range_nonempty _) (fun y ⟨r, hr⟩ => hr ▸ hdmono r.2.le)
    · filter_upwards [self_mem_nhdsWithin] with s hst
      exact csInf_le ⟨D s ω,fun y ⟨r,hr⟩ => hr ▸ hdmono r.2.le⟩ ⟨⟨t,hst⟩,rfl⟩
  obtain ⟨l,hl⟩ := L.leftLim ω t ht
  rw [leftLim_eq_of_tendsto hl]
  exact leftLim_eq_of_tendsto ((tendsto_const_nhds.add hl).sub hR)
