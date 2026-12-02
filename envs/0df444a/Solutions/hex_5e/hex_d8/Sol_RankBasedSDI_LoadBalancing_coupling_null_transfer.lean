-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.coupling_null_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:12:32.882145+00:00
-- url     : https://prove2.me/submissions/e75d8905-b755-4a7f-8666-6f91b86d535e

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] {m : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (Zlim : Ω' → ℝ → Fin m → ℝ) (h : CouplingConverges P P' Z Zlim)
    (Φ : (ℝ≥0 → Fin m → ℝ) → ℝ) (hΦm : Measurable Φ)
    (hΦclosed : ∀ (f : ℕ → ℝ → Fin m → ℝ) (g : ℝ → Fin m → ℝ),
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) →
      Tendsto (fun k => Φ (fun t => f k t)) atTop (𝓝 0) → Φ (fun t => g t) = 0)
    (hZ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |Φ (fun t => Z n ω t)|}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P', Φ (fun t => Zlim ω t) = 0 := by
  obtain ⟨Ω'', m'', P'', Y, Ylim, hP, hYn, hYl, hcad, hconv⟩ := h
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hYn
  have hlaw : ∀ k, IdentDistrib (fun ω (t : ℝ≥0) => Y (k + k0) ω t)
      (fun ω (t : ℝ≥0) => Z (k + k0) ω t) P'' P := fun k => hk0 (k + k0) (by omega)
  have hTM : TendstoInMeasure P'' (fun k ω => Φ (fun t => Y (k + k0) ω t)) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_ne_top fun ε hε hεt => ?_
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    have hset : ∀ k, P'' {ω | ε ≤ edist (Φ (fun t => Y (k + k0) ω t)) 0} =
        P {ω | ε.toReal ≤ |Φ (fun t => Z (k + k0) ω t)|} := by
      intro k
      have hA : MeasurableSet {f : ℝ≥0 → Fin m → ℝ | ε.toReal ≤ |Φ f|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp hΦm)
      have := (hlaw k).measure_mem_eq hA
      have e1 : {ω | ε ≤ edist (Φ (fun t => Y (k + k0) ω t)) 0} =
          (fun ω (t : ℝ≥0) => Y (k + k0) ω t) ⁻¹' {f | ε.toReal ≤ |Φ f|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, edist_dist, Real.dist_eq, sub_zero]
        exact ENNReal.le_ofReal_iff_toReal_le hεt (abs_nonneg _)
      rw [e1, this]
      rfl
    simp_rw [hset]
    exact (hZ _ hεr).comp (tendsto_add_atTop_nat k0)
  obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae
  have hY0 : ∀ᵐ ω ∂P'', Φ (fun t => Ylim ω t) = 0 := by
    filter_upwards [hae, hconv] with ω h1 h2
    refine hΦclosed (fun j => Y (ns j + k0) ω) (Ylim ω) (fun t ht => ?_) h1
    exact (h2 t ht).comp ((tendsto_add_atTop_nat k0).comp hns.tendsto_atTop)
  have hA : MeasurableSet {f : ℝ≥0 → Fin m → ℝ | Φ f ≠ 0} :=
    (hΦm (measurableSet_singleton 0)).compl
  have h1 := hYl.measure_mem_eq hA
  rw [ae_iff] at hY0 ⊢
  have e2 : {ω | ¬ Φ (fun t => Zlim ω t) = 0} = (fun ω (t : ℝ≥0) => Zlim ω t) ⁻¹' {f | Φ f ≠ 0} :=
    rfl
  have e3 : {ω | ¬ Φ (fun t => Ylim ω t) = 0} = (fun ω (t : ℝ≥0) => Ylim ω t) ⁻¹' {f | Φ f ≠ 0} :=
    rfl
  rw [e2, ← h1, ← e3, hY0]
