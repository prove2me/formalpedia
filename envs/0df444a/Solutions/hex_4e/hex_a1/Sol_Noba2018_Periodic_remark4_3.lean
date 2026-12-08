-- Prove2me | solution 1 for Noba2018.Periodic.remark4_3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:51:59.215589+00:00
-- url     : https://prove2.me/submissions/31ff7589-d47a-4cdb-82ba-204d6315209d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_ad.hex_77.Thm_Noba2018_Periodic_gaussianRootRescaling
import Theorems.hex_b3.hex_e8.Thm_Noba2018_Periodic_candidatePositiveOfOrigin
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Theorems.hex_03.hex_62.Thm_AvramDividend_Classical_gaussian_scale_right_derivative_of_positive_esscher_root

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hσ : 0 < L.σ) :
    let J := ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂L.ν
    let R := fun r : ℝ => L.σ / Real.sqrt (2*r) *
      (r - L.σ^2/2 * phi L (q+r)^2)
    Tendsto (fun r : ℝ => L.σ * phi L (q+r) / Real.sqrt (2*r))
      atTop (𝓝 1) ∧
    (J < ⊤ → Tendsto R atTop (𝓝 L.drift)) ∧
    (J = ⊤ → Tendsto R atTop atTop) ∧
    ((J = ⊤ ∨ (J < ⊤ ∧ 0 < L.drift)) →
      ∀ᶠ r in atTop, 0 < candidate L q r W) := by
  dsimp only
  let θ (r : ℝ) := phi L (q+r)
  let J := ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂L.ν
  let R (r : ℝ) := L.σ / Real.sqrt (2*r) * (r-L.σ^2/2*(θ r)^2)
  have hrF : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  have hRoot : ∀ᶠ r in atTop, L.ψ (θ r) = q+r := hrF.mono fun r hr =>
    (Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)).2.1.1.2
  have hθ : Tendsto θ atTop atTop := by
    refine tendsto_atTop.2 fun p => ?_
    let s := max p 1
    have hs : 0 ≤ s := zero_le_one.trans (le_max_right _ _)
    filter_upwards [hrF,eventually_gt_atTop (L.ψ s-q)] with r hr hrg
    have hDom := (Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)).2.2
    exact (le_max_left _ _).trans (le_of_not_gt fun h => by linarith [(hDom s hs).1 h])
  obtain ⟨hQ,hD,hI⟩ := gaussianExponentAsymptotics L
  obtain ⟨hB,hRfin,hRtop⟩ := gaussianRootRescaling L.ψ θ L.σ q hσ hθ hRoot hQ
  have hFin : J < ⊤ → Tendsto R atTop (𝓝 L.drift) := fun hJ => hRfin L.drift (hD hJ)
  have hTop : J = ⊤ → Tendsto R atTop atTop := fun hJ => hRtop (hI hJ)
  have hW0 := scaleFunction_zero_origin_gaussian_without_standing L q hq W hW hσ
  obtain ⟨hqφ,hRq,_⟩ := Bridges.positive_root_and_scale_transform_domain L hL q hq
  have hD₀ : derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal) := by
    have h := gaussian_scale_right_derivative_of_positive_esscher_root L q hq W hW hσ
      (phi L q) hqφ hRq.1.2
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp h).liminf_eq
  refine ⟨hB,hFin,hTop,?_⟩
  intro hJ
  have hRp : ∀ᶠ r in atTop, 0 < R r := by
    rcases hJ with hJ | ⟨hJ,hp⟩
    · exact (tendsto_atTop.1 (hTop hJ) 1).mono (fun r hr => zero_lt_one.trans_le hr)
    · exact (hFin hJ).eventually (Ioi_mem_nhds hp)
  filter_upwards [hrF,hRp] with r hr hRp'
  have hF : 0 ≤ L.σ / Real.sqrt (2*r) := div_nonneg hσ.le (Real.sqrt_nonneg _)
  have hd : 0 < r-L.σ^2/2*(θ r)^2 := pos_of_mul_pos_right hRp' hF
  have hO : hPositiveAtZero L q r W := by
    unfold hPositiveAtZero
    rw [hW0,mul_zero,sub_zero,hD₀]
    apply EReal.coe_lt_coe_iff.mpr
    change (θ r)^2/r < 2/L.σ^2
    apply (div_lt_div_iff₀ hr (sq_pos_of_pos hσ)).2
    nlinarith [hd]
  exact candidatePositiveOfOrigin L hL q r hq hr W hW hcm hO

#print axioms solution
