-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.pureJumpOriginSecantOfGrowth
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:18.175534+00:00
-- url     : https://prove2.me/submissions/ee76c531-7c96-40a8-aeb7-ce67087b5589

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_ff.hex_33.Thm_Noba2018_Periodic_Bridges_rightSecantFromLaplacePair
import Theorems.hex_ea.hex_02.Thm_Noba2018_Periodic_Bridges_laplaceReciprocalPair
import Theorems.hex_99.hex_f4.Thm_Noba2018_Periodic_Bridges_laplaceReciprocalGrowth
import Theorems.hex_f9.hex_81.Thm_Noba2018_Periodic_Bridges_laplacePairConstants
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hW0 : W 0 = 0)
    (hDbl : ∀ᶠ θ : ℝ in atTop, L.ψ (2*θ)-q ≤ 8*(L.ψ θ-q))
    (hSubQ : Tendsto (fun θ : ℝ => (L.ψ θ-q)/θ^2) atTop (𝓝 0)) :
    rightSlopeZero W = ⊤ := by
  let D := fun θ : ℝ => L.ψ θ-q
  let G := fun θ : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*W t
  have hRoot := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL q hq
  have hD : ∀ᶠ θ : ℝ in atTop, 0 < D θ ∧ D (2*θ) ≤ 8*D θ := by
    filter_upwards [eventually_gt_atTop (phi L q), hDbl] with θ hθ hd
    exact ⟨sub_pos.mpr ((hRoot.2.2 θ (hRoot.1.trans hθ).le).1 hθ), hd⟩
  have hA : ∀ᶠ θ : ℝ in atTop,
      IntegrableOn (fun t => Real.exp (-θ*t)*W t) (Ioi 0) ∧ G θ = 1/D θ := by
    filter_upwards [eventually_gt_atTop (phi L q)] with θ hθ
    have hθ0 := hRoot.1.trans hθ
    have hp := (hRoot.2.2 θ hθ0.le).1 hθ
    simpa [G,D,one_div,neg_mul] using hW.2.2.2.2 θ hθ0.le hp
  have h16 : Tendsto (fun θ : ℝ => 16*θ) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop (z/16)] with θ hθ
    linarith
  have hPair := Noba2018.Periodic.Bridges.laplaceReciprocalPair G D hD
    (hA.mono fun _ h => h.2)
  have hLaps : ∀ᶠ θ : ℝ in atTop,
      IntegrableOn (fun t => Real.exp (-θ*t)*W t) (Ioi 0) ∧
      IntegrableOn (fun t => Real.exp (-(16*θ)*t)*W t) (Ioi 0) ∧
      (1/4096)*G θ ≤ G (16*θ) := by
    filter_upwards [hA,h16.eventually hA,hPair] with θ a b p
    exact ⟨a.1,b.1,p⟩
  have hAt := Noba2018.Periodic.Bridges.laplaceReciprocalGrowth D
    (hD.mono fun _ h => h.1) hSubQ
  have hLarge : Tendsto (fun θ : ℝ => θ^2*G θ) atTop atTop := by
    apply hAt.congr'
    filter_upwards [hA] with θ hθ
    rw [hθ.2]
  have hlim := Noba2018.Periodic.Bridges.rightSecantFromLaplacePair W 16 (1/4096)
    (by norm_num) Noba2018.Periodic.Bridges.laplacePairConstants hW.2.1
    hW.2.2.2.1 hLaps hLarge
  simpa only [rightSlopeZero,hW0,sub_zero,Function.comp_def] using (EReal.tendsto_coe_atTop.comp hlim).liminf_eq
