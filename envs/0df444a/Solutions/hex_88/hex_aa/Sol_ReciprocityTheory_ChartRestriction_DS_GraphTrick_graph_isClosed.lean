-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.GraphTrick.graph_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:04.741051+00:00
-- url     : https://prove2.me/submissions/dbb1409f-cb1b-45ae-93fd-f6c11f3c7ead

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace ReciprocityTheory.ChartRestriction.DS.GraphTrick
theorem _root_.solution (ρ : G → (H →L[ℂ] H)) (w₀ : H) : IsClosed (graph μ ρ w₀ : Set (WithLp 2 (H × Lp ℂ 2 μ))) := by
  refine IsSeqClosed.isClosed (fun {u} {p} hu hlim => ?_)
  have h1 : Tendsto (fun n => (u n).fst) atTop (𝓝 p.fst) :=
    ((WithLp.fstL 2 ℂ H (Lp ℂ 2 μ)).continuous.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (u n).snd) atTop (𝓝 p.snd) :=
    ((WithLp.sndL 2 ℂ H (Lp ℂ 2 μ)).continuous.tendsto p).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have hall : ∀ᵐ g ∂μ, ∀ k, ((u k).snd : G → ℂ) g = ⟪w₀, ρ g (u k).fst⟫_ℂ := ae_all_iff.mpr (fun k => hu k)
  show ((p.snd : G → ℂ)) =ᵐ[μ] fun g => ⟪w₀, ρ g p.fst⟫_ℂ
  filter_upwards [hae, hall] with g hg1 hg2
  have h3 : Tendsto (fun i => ((u (ns i)).snd : G → ℂ) g) atTop (𝓝 ⟪w₀, ρ g p.fst⟫_ℂ) := by
    simp_rw [hg2]
    have h4 : Tendsto (fun i => (u (ns i)).fst) atTop (𝓝 p.fst) := h1.comp hns.tendsto_atTop
    exact (((innerSL ℂ w₀).comp (ρ g)).continuous.tendsto p.fst).comp h4
  exact tendsto_nhds_unique hg1 h3
end ReciprocityTheory.ChartRestriction.DS.GraphTrick
