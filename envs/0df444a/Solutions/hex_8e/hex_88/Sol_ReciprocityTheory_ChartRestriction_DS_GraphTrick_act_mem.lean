-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.GraphTrick.act_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:39:48.789156+00:00
-- url     : https://prove2.me/submissions/6ce73f4c-c5d0-422e-a422-c175704f1306

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA
import Theorems.hex_ab.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_rt_ae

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
variable (ρ : G → (H →L[ℂ] H)) (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)
variable {ρ}
namespace ReciprocityTheory.ChartRestriction.DS.GraphTrick
theorem _root_.solution (hmul : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (w₀ : H) (h : G) {p : WithLp 2 (H × Lp ℂ 2 μ)}
    (hp : p ∈ graph μ ρ w₀) : act ρ hR h p ∈ graph μ ρ w₀ := by
  have hp' : ((p.snd : G → ℂ)) =ᵐ[μ] fun g => ⟪w₀, ρ g p.fst⟫_ℂ := hp
  show ((rt hR h p.snd : G → ℂ)) =ᵐ[μ] fun g => ⟪w₀, ρ g (ρ h p.fst)⟫_ℂ
  refine (rt_ae hR h p.snd).trans
    (((hR h).quasiMeasurePreserving.ae_eq_comp hp').trans (ae_of_all _ (fun g => ?_)))
  show ⟪w₀, ρ (g * h) p.fst⟫_ℂ = ⟪w₀, ρ g (ρ h p.fst)⟫_ℂ
  rw [hmul]
  rfl
end ReciprocityTheory.ChartRestriction.DS.GraphTrick
