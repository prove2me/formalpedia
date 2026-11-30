-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_generator_quadrature_path
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:34:21.681029+00:00
-- url     : https://prove2.me/submissions/c540b6eb-df48-4853-9e43-e12b144abd4a

import Mathlib
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_ff.hex_d7.Thm_AvramDividend_Classical_avram_locmoll_band_left_limit_cap
import Theorems.hex_a2.hex_76.Thm_AvramDividend_Classical_postPaymentReserve_cadlag_adapted
import Theorems.hex_64.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_uniform_left_quadrature
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Drift : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        (T/((n : ℝ)+1)) * Real.exp (-(q*(u i : ℝ))) *
          (X.generator g (Y (u i)) - q*g (Y (u i))) else 0
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n ω, |Drift n ω| ≤ B) ∧
      (∀ ω, Tendsto (fun n => Drift n ω) atTop (𝓝 (G ω))) := by 
  intro G Drift
  classical
  let f : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc : ∀ y, clip y ∈ Icc δ R := fun y =>
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hfc : ContinuousOn f (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hfclip : Continuous (f ∘ clip) :=
    hfc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hfc.norm).bddAbove
  let B := max K 0
  let F : ℝ≥0 → ℝ → ℝ := fun s y => Real.exp (-(q*(s : ℝ)))*f (clip y)
  have hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2) := by
    exact (Real.continuous_exp.comp ((continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)).neg)).mul
      (hfclip.comp continuous_snd)
  have hb (s : ℝ≥0) (y : ℝ) : |F s y| ≤ B := by
    dsimp [F]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le s.2))
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans ((hK ⟨clip y,hc y,rfl⟩).trans (le_max_left _ _))
  let Y : Ω → ℝ≥0 → ℝ := fun ω s => x+X.X s ω-rightLimit D s ω
  have hY (ω : Ω) (s : ℝ≥0) (hs : 0 < s) : Tendsto (Y ω) (𝓝[<] s) (𝓝 (Function.leftLim (Y ω) s)) := by
    obtain ⟨l,hl⟩ := (postPaymentReserve_cadlag_adapted X x D hD.1.1).2.1 ω s hs
    letI : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
    rw [leftLim_eq_of_tendsto hl]
    exact hl
  have hclip (y : ℝ) (hy : y ∈ Icc δ R) : clip y = y := by
    simp only [clip,min_eq_right hy.2,max_eq_right hy.1]
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
  let Q : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0)
  have hQ (n : ℕ) (ω : Ω) : Q n ω = Drift n ω := by
    apply Finset.sum_congr rfl
    intro i hi
    change ((T.toNNReal : ℝ)/((n : ℝ)+1))*(if u n i < θ ω then F (u n i) (Y ω (u n i)) else 0) =
      (if u n i < θ ω then (T/((n : ℝ)+1))*Real.exp (-(q*(u n i : ℝ)))*(X.generator g (Y ω (u n i))-q*g (Y ω (u n i))) else 0)
    by_cases hm : u n i < θ ω
    · simp only [if_pos hm,Real.coe_toNNReal _ hT,F,hclip _ (hprefix ω _ hm),Y,f]
      ring
    · simp only [if_neg hm,mul_zero]
  have hG (ω : Ω) : (∫ t in Ioc (0 : ℝ) (θ ω : ℝ), F t.toNNReal (Function.leftLim (Y ω) t.toNNReal)) = G ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 := Real.toNNReal_pos.mpr ht.1
    have htθ : t.toNNReal ≤ θ ω := by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht.2
    have hb' := (avram_locmoll_band_left_limit_cap X x C D hD δ R θ hprefix ω t.toNNReal ht0 htθ).1
    simp only [F,hclip _ hb',Real.coe_toNNReal _ ht.1.le,Y,f]
  have hpath (ω : Ω) := avram_locmoll_uniform_left_quadrature T.toNNReal (θ ω) (hθle ω)
    (Y ω) (hY ω) F hF B (le_max_right _ _) (fun s _ => hb s (Y ω s))
  refine ⟨(T.toNNReal : ℝ)*B,by positivity,fun n ω => ?_,fun ω => ?_⟩
  · rw [← hQ n ω]; exact (hpath ω).1 n
  · convert (hpath ω).2 using 1
    · funext n; exact (hQ n ω).symm
    · rw [hG ω]

