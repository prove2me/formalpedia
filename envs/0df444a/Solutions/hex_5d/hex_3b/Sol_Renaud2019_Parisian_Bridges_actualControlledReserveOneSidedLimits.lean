-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualControlledReserveOneSidedLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:46:18.293397+00:00
-- url     : https://prove2.me/submissions/9adda0a5-e212-4d92-ae26-3184e13f9fc5

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    let U := riskProcess L x D
    let V (t : ℝ) := U t.toNNReal ω
    (∀ s > 0, ∃ l ≥ V s, Tendsto V (𝓝[<] s) (𝓝 l)) ∧
    (∀ s ≥ 0, Tendsto V (𝓝[>] s)
      (𝓝 (x+L.X s.toNNReal ω-rightLimit D s.toNNReal ω))) ∧
    (∀ s : ℝ≥0, 0 < s → ∃ l ≥ U s ω, Tendsto (fun r => U r ω) (𝓝[<] s) (𝓝 l)) ∧
    (∀ s : ℝ≥0, ∃ l ≤ U s ω, Tendsto (fun r => U r ω) (𝓝[>] s) (𝓝 l)) := by
  dsimp only
  let U := riskProcess L x D
  let V (t : ℝ) := U t.toNNReal ω
  obtain ⟨_,_,_,hXR,hDL,hDR⟩ := Renaud2019.Parisian.Bridges.realProjectedPaymentPaths L D hD ω
  have hDL' (s : ℝ≥0) : Tendsto (fun r => D r ω) (𝓝[<] s) (𝓝 (D s ω)) :=
    (hD.2.2.1 ω s).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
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
  have hD₁ (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
    exact le_csInf (Set.range_nonempty _) (fun y ⟨r,hr⟩ => hr ▸ hmono r.2.le)
  have hUl (s : ℝ≥0) (hs : 0 < s) : ∃ l ≥ U s ω, Tendsto (fun r => U r ω) (𝓝[<] s) (𝓝 l) := by
    obtain ⟨l,hl⟩ := L.leftLim ω s hs
    exact ⟨x+l-D s ω, sub_le_sub_right (add_le_add_right (L.noPosJumps ω s l hs hl) x) _,
      (hl.const_add x).sub (hDL' s)⟩
  refine ⟨?_,?_,hUl,?_⟩
  · intro s hs
    have hs' : (0:ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
    obtain ⟨l,hl₀,hl⟩ := hUl s.toNNReal hs'
    have hmap : Tendsto Real.toNNReal (𝓝[<] s) (𝓝[<] s.toNNReal) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.toNNReal_lt_toNNReal_iff hs).mpr ht
    exact ⟨l,hl₀,hl.comp hmap⟩
  · intro s hs
    exact (((hXR s hs).mono Ioi_subset_Ici_self).tendsto.const_add x).sub (hDR s hs)
  · intro s
    have hDX : Tendsto (fun r => D r ω) (𝓝[>] s) (𝓝 (rightLimit D s ω)) := by
      rw [← hR s]
      exact hmono.tendsto_rightLim s
    have hX' := ((L.rightCont ω s).mono Ioi_subset_Ici_self).tendsto
    exact ⟨x+L.X s ω-rightLimit D s ω, sub_le_sub_left (hD₁ s) _, (hX'.const_add x).sub hDX⟩
