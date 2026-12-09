-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.secondScaleBasic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:53:29.395299+00:00
-- url     : https://prove2.me/submissions/8bb68310-9fa9-4b54-9201-133951e112b2

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_59.hex_40.Thm_Noba2018_Periodic_Bridges_tiltedScaleTail
import Theorems.hex_fb.hex_92.Thm_Noba2018_Periodic_Bridges_tiltedScaleDerivative
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    0 < θ ∧ L.ψ θ = p+q ∧ phi L q < θ ∧
    (∀ x ≤ 0, Z x = Real.exp (θ*x)) ∧
    (∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))) ∧
    (∀ x > 0, HasDerivAt Z (g x) x) := by
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  have hn : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have h0 : L.ψ 0 = 0 := by
    simp [SpectrallyNegativeLevy.ψ, laplaceExponent]
  have hlarge (k : ℝ) : ∃ t : ℝ, 0 < t ∧ k < L.ψ t := by
    let k' := max k 1 + 1
    have hk' : 0 < k' := by dsimp [k']; linarith [le_max_right k (1 : ℝ)]
    obtain ⟨hθ', hrt', _⟩ :=
      Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn k' hk'
    refine ⟨_, hθ', ?_⟩
    rw [hrt'.1.2]
    dsimp [k']
    linarith [le_max_left k (1 : ℝ)]
  obtain ⟨hθ, hroot, _⟩ :=
    Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hn (p+q) (by linarith)
  change 0 < θ at hθ
  have he : L.ψ θ = p+q := hroot.1.2
  obtain ⟨_, hdom⟩ := Kyprianou.Ch08.StageB.source_result81_convex_root_bridge
    L.ψ h0 (levy_laplace_exponent_convexOn_nonnegative L)
    ((levy_laplace_exponent_continuousOn_nonnegative L).mono Ioi_subset_Ici_self) hlarge q hq
  have hψ : q < L.ψ θ := by rw [he]; linarith
  have hlt : phi L q < θ := (hdom θ hθ.le).2 hψ
  obtain ⟨hInt, hLap⟩ := hW.2.2.2.2 θ hθ.le hψ
  have hInt' : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0) := by
    simpa only [neg_mul] using hInt
  have hLap' : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = p⁻¹ := by
    have hp' : L.ψ θ-q = p := by rw [he]; ring
    simpa only [neg_mul, hp'] using hLap
  have hZ (x : ℝ) : Z x = if x < 0 then Real.exp (θ*x) else
       Real.exp (θ*x) - p*(∫ y in (0:ℝ)..x, Real.exp (θ*(x-y))*W y) := by
    unfold Z parisianScale secondScale
    change (if 0 ≤ x then AvramDividend.Penalty2015.exponentialScale L q W θ x
      else Real.exp (θ*x) * (1-(L.ψ θ-q)*∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y)) = _
    by_cases hx : x < 0
    · rw [if_neg (not_le_of_gt hx), if_pos hx]
      have hvan : (∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) = 0 := by
        calc
          _ = (∫ _ in (0 : ℝ)..x, (0 : ℝ)) := by
            apply intervalIntegral.integral_congr_uIoo
            rw [uIoo_of_ge hx.le]
            intro y hy
            simp [hW.1 y hy.2]
          _ = 0 := intervalIntegral.integral_zero
      rw [hvan]
      ring
    · rw [if_pos (le_of_not_gt hx), if_neg hx, AvramDividend.Penalty2015.exponentialScale,
        if_neg hx, he]
      ring
  refine ⟨hθ, he, hlt, ?_, ?_, ?_⟩
  · intro x hx
    change Z x = Real.exp (θ*x)
    by_cases hl : x < 0
    · rw [hZ, if_pos hl]
    · have hEq : x = 0 := le_antisymm hx (le_of_not_gt hl)
      rw [hEq, hZ]
      simp
  · intro x
    change Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))
    rw [hZ]
    exact Noba2018.Periodic.Bridges.tiltedScaleTail W p θ hp hW.1 hInt' hLap' x
  · intro x hx
    have hWm : Measurable W := by
      apply Monotone.measurable
      intro a b hab
      by_cases ha : a < 0
      · rw [hW.1 a ha]
        by_cases hb : b < 0
        · rw [hW.1 b hb]
        · exact hW.2.1 b (le_of_not_gt hb)
      · exact hW.2.2.2.1 (le_of_not_gt ha) ((le_of_not_gt ha).trans hab) hab
    have hh := Noba2018.Periodic.Bridges.tiltedScaleDerivative W p θ x hx hW.2.2.1 hWm
    rw [← (show Z = _ from funext hZ)] at hh
    exact hh
