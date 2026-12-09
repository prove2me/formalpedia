-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.profileRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:53.422803+00:00
-- url     : https://prove2.me/submissions/6cab13f1-0d73-4387-8667-96ef9dcc5ed9

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_51.hex_ec.Thm_Renaud2019_Parisian_Bridges_profileDifferentiability
import Theorems.hex_71.hex_08.Thm_Renaud2019_Parisian_Bridges_profileOriginJet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (b : ℝ)
    (hb : 0 ≤ b) (hgb : 0 < parisianDeriv L p q W b)
    (hmin : ∀ x ≥ 0, parisianDeriv L p q W b ≤ parisianDeriv L p q W x)
    (hWC : ContDiffOn ℝ 1 W (Ioi 0))
    (h0U : ¬ L.BoundedVariation → W 0 = 0)
    (hGau : 0 < L.σ →
      let D (x : ℝ) := if x = 0 then 2/L.σ^2 else deriv W x
      (∀ x ≥ 0, HasDerivWithinAt W (D x) (Ici 0) x) ∧ ContinuousOn D (Ici 0)) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    Continuous Z →
    (∀ x ≤ 0, Z x = Real.exp (θ*x)) →
    (∀ x > 0, HasDerivAt Z (g x) x) →
    HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 →
    Continuous f ∧ ContDiffOn ℝ 1 f (Ici 0) ∧ ContDiffOn ℝ 2 f (Iic 0) ∧
    (¬ L.BoundedVariation → ContDiffOn ℝ 2 f (Ioi 0) ∧ DifferentiableAt ℝ f 0) ∧
    (0 < L.σ → ContDiffOn ℝ 2 f (Ici 0)) ∧
    (∀ x ≤ 0, f x = (g b)⁻¹*Real.exp (θ*x)) ∧
    HasDerivWithinAt f (g 0/g b) (Ici 0) 0 ∧
    (0 < L.σ → boundarySecond f 0 = if b = 0 then 0 else (θ*g 0-p*(2/L.σ^2))/g b) := by
  classical
  dsimp only
  intro hZc hZn hZd hZ0
  let θ := phi L (p+q)
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  have hZ00 : Z 0 = 1 := by
    change parisianScale L p q W 0 = 1
    rw [hZn 0 le_rfl,mul_zero,Real.exp_zero]
  have hg0 : g 0 = θ-p*W 0 := by
    change θ*Z 0-p*W 0 = _; rw [hZ00,mul_one]
  have hgC : ContinuousOn g (Ici 0) := (hZc.continuousOn.const_mul θ).sub (hW.2.2.1.const_mul p)
  have hZR (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt Z (g x) (Ici 0) x := by
    rcases hx.eq_or_lt with he|hx
    · have h : x=0 := he.symm
      subst x
      rw [hg0]
      exact hZ0
    · exact (hZd x hx).hasDerivWithinAt
  have hRight := Bridges.profileDifferentiability L p q W (Ici 0) (uniqueDiffOn_Ici 0) b hgb hZR hgC
  have hOrigin := Bridges.profileOriginJet L p q W b hb hgb hRight.2.1
    (hRight.1.differentiableOn (by norm_num) 0 (mem_Ici.mpr le_rfl))
  have hNeg (x : ℝ) (hx : x ≤ 0) : f x = (g b)⁻¹*Real.exp (θ*x) := by
    change (if x ≤ b then Z x/g b else _) = _
    have H : Z x = Real.exp (θ*x) := hZn x hx
    rw [if_pos (hx.trans hb),H,div_eq_mul_inv,mul_comm]
  have hFn : ContDiffOn ℝ 2 f (Iic 0) := by
    have H : ContDiff ℝ 2 (fun x : ℝ => (g b)⁻¹*Real.exp (θ*x)) := by fun_prop
    exact H.contDiffOn.congr hNeg
  have hFc : Continuous f := by
    rw [← continuousOn_univ]
    apply ContinuousOn.if
    · rintro a ⟨_,ha⟩
      change a ∈ frontier (Iic b) at ha
      rw [frontier_Iic] at ha
      rcases mem_singleton_iff.mp ha with rfl
      simp
    · exact (hZc.div_const _).continuousOn
    · have H : Continuous (fun x : ℝ => x-b+Z b/g b) := by fun_prop
      exact H.continuousOn
  let G (x : ℝ) := θ*g x-p*deriv W x
  have hG (x : ℝ) (hx : 0 < x) : HasDerivAt g (G x) x :=
    ((hZd x hx).const_mul θ).sub
      (((hWC.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt.const_mul p)
  have hGc : ContinuousOn G (Ioi 0) :=
    ((hgC.mono Ioi_subset_Ici_self).const_mul θ).sub
      ((hWC.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).const_mul p)
  have hbD (hb' : 0 < b) : G b = 0 := by
    have hMem : ∀ᶠ y : ℝ in 𝓝 b, y ∈ Ioi (0:ℝ) := Ioi_mem_nhds hb'
    have H : IsLocalMin g b := hMem.mono (fun y hy => hmin y (le_of_lt (mem_Ioi.mp hy)))
    exact H.hasDerivAt_eq_zero (hG b hb')
  have hPos := Bridges.profileDifferentiability L p q W (Ioi 0) (uniqueDiffOn_Ioi 0) b hgb
    (fun x hx => (hZd x hx).hasDerivWithinAt) (hgC.mono Ioi_subset_Ici_self)
  have hF2 : ContDiffOn ℝ 2 f (Ioi 0) :=
    hPos.2.2 G (fun x hx => (hG x hx).hasDerivWithinAt) hbD hGc
  have h0 (hu : ¬ L.BoundedVariation) : DifferentiableAt ℝ f 0 := by
    have hRG : HasDerivWithinAt f (θ/g b) (Ici 0) 0 := by
      have H := hOrigin.1
      change HasDerivWithinAt f (g 0/g b) (Ici 0) 0 at H
      rwa [hg0,h0U hu,mul_zero,sub_zero] at H
    have hT := ((((hasDerivAt_id (0:ℝ)).const_mul θ).exp).const_mul ((g b)⁻¹))
    have hL : HasDerivWithinAt f (θ/g b) (Iic 0) 0 := by
      have hh := hT.hasDerivWithinAt (s:=Iic 0)
      have hd : HasDerivWithinAt (fun x => (g b)⁻¹*Real.exp (θ*x)) (θ/g b) (Iic 0) 0 := by
        have hK : θ/g b = (g b)⁻¹*(Real.exp (θ*(0:ℝ))*(θ*1)) := by simp [div_eq_mul_inv,mul_comm]
        rw [hK]
        exact hh
      exact hd.congr hNeg (hNeg 0 le_rfl)
    have hh := hL.union hRG
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at hh
    exact hh.differentiableAt
  have hGauss (hσ : 0 < L.σ) :
      let d := θ*g 0-p*(2/L.σ^2)
      ContDiffOn ℝ 2 f (Ici 0) ∧ (boundarySecond f 0 = if b = 0 then 0 else d/g b) := by
    dsimp only
    obtain ⟨hDW,hCW⟩ := hGau hσ
    let R (x : ℝ) := θ*g x-p*(if x=0 then 2/L.σ^2 else deriv W x)
    have hR (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt g (R x) (Ici 0) x :=
      ((hZR x hx).const_mul θ).sub ((hDW x hx).const_mul p)
    have hcR : ContinuousOn R (Ici 0) := (hgC.const_mul θ).sub (hCW.const_mul p)
    have hRD : HasDerivWithinAt g (θ*g 0-p*(2/L.σ^2)) (Ici 0) 0 := by
      have H := hR 0 le_rfl
      rwa [show R 0 = θ*g 0-p*(2/L.σ^2) by simp [R]] at H
    refine ⟨?_,hOrigin.2 _ hRD⟩
    by_cases h : b = 0
    · subst b
      have H : ContDiff ℝ 2 (fun y : ℝ => y-0+Z 0/g 0) := by fun_prop
      apply H.contDiffOn.congr
      intro x hx
      rcases (mem_Ici.mp hx).eq_or_lt with he|he
      · have hk : x=0 := he.symm
        subst x
        simp [f,barrierProfile,Z,g]
      · exact if_neg he.not_ge
    · apply hRight.2.2 R hR _ hcR
      intro _
      have hB : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
      simpa only [R,if_neg h] using hbD hB
  exact ⟨hFc,hRight.1,hFn,fun h => ⟨hF2,h0 h⟩,fun h => (hGauss h).1,hNeg,hOrigin.1,
    fun h => (hGauss h).2⟩
