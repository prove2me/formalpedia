-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_masked_cell_bias_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:56:52.397654+00:00
-- url     : https://prove2.me/submissions/14488a20-6c49-49a4-819e-1fda26207a03

import Mathlib
import Theorems.hex_67.hex_13.Thm_AvramDividend_Classical_avram_locmoll_uniform_capped_transition_generator
import Theorems.hex_11.hex_6e.Thm_AvramDividend_Classical_avram_locmoll_predictable_masked_kernel_bias
import Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_c0.hex_72.Thm_AvramDividend_Classical_avram_locmoll_band_masked_cell_integrable
import Theorems.hex_a2.hex_76.Thm_AvramDividend_Classical_postPaymentReserve_cadlag_adapted
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Transfer the uniform transition estimate to the predictable cells. -/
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
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω-rightLimit D t ω
    let A : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
        E (u n i)*f (Y (u n i) ω) else 0
    let B : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      (T/((n : ℝ)+1))*E (u n i)*(X.generator g (Y (u n i) ω)-q*g (Y (u n i) ω))
      else 0
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1),
      |(∫ ω, A n i ω ∂P)-(∫ ω, B n i ω ∂P)| ≤ T/((n : ℝ)+1)*ε := by
  classical
  intro f u E Y A B ε hε
  letI : IsProbabilityMeasure P := X.isProbability
  by_cases hT0 : T = 0
  · subst T
    apply Eventually.of_forall
    intro n i hi
    simp [u,A,B,E,Y]
  have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  let d : ℕ → ℝ := fun n => T / ((n : ℝ)+1)
  have hdpos (n : ℕ) : 0 < d n := div_pos hTp (by positivity)
  have hdlim : Tendsto d atTop (𝓝 0) := by
    simpa [d,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hdlim' : Tendsto d atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdlim, Eventually.of_forall hdpos⟩
  have hU := avram_locmoll_uniform_capped_transition_generator X hX hBV q hq
    δ R hδ (hδx.trans hxR) g hg hZero ε hε
  have hUn := hdlim'.eventually hU
  obtain ⟨hf,M,K,hM,hK,hbound,hLip⟩ :=
    avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  let r : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc (y : ℝ) : clip y ∈ Icc δ R :=
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hrc : ContinuousOn r (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hrc' : Continuous (r ∘ clip) :=
    hrc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hrc
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL δ ⟨le_rfl,(hδx.trans hxR).le⟩)
  have hI := avram_locmoll_band_masked_cell_integrable X hX hBV q hq C hC x hx hxc
    D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss
  filter_upwards [hUn] with n hn
  intro i hi
  let s := u n i
  let t := u n (i+1)
  have htime (j : ℕ) : (u n j : ℝ) = (j : ℝ)*d n := by
    simp [u,d,Real.coe_toNNReal _ hT,mul_div_assoc]
  have htime' : (t : ℝ) = (s : ℝ)+d n := by
    dsimp [s,t]
    rw [htime,htime,Nat.cast_add,Nat.cast_one]
    ring
  have hst : s ≤ t := NNReal.coe_le_coe.mp (by linarith [hdpos n,htime'])
  have hdt : t-s = (d n).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hst,Real.coe_toNNReal _ (hdpos n).le]
    linarith
  have hEt : E t = E s * Real.exp (-(q*d n)) := by
    dsimp [E]
    rw [← Real.exp_add,htime']
    congr 1
    ring
  have hEs : 0 ≤ E s := Real.exp_nonneg _
  have hEs1 : E s ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (by positivity)))
  let W : Set Ω := {ω | s < θ ω}
  have hW : MeasurableSet[𝓕.rightCont s] W := by
    have hm := hstop s
    simpa only [W,Set.compl_setOf,not_le,WithTop.coe_lt_coe] using hm.compl
  have hY : Measurable[𝓕.rightCont s] (Y s) :=
    (postPaymentReserve_cadlag_adapted X x D hD.1.1).2.2 s
  let F : ℝ → ℝ → ℝ := fun y z =>
    E s * (Real.exp (-(q*d n))*f (y+z) - f y - d n*r (clip y))
  have hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    apply Continuous.measurable
    exact continuous_const.mul ((continuous_const.mul
      (hf.comp (continuous_fst.add continuous_snd))).sub (hf.comp continuous_fst) |>.sub
        (continuous_const.mul (hrc'.comp continuous_fst)))
  have hFB (y z : ℝ) : |F y z| ≤
      |E s| *(|Real.exp (-(q*d n))| *M+M+|d n| *L) := by
    dsimp [F]
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ |Real.exp (-(q*d n))*f (y+z)-f y| + |d n*r (clip y)| := abs_sub _ _
      _ ≤ (|Real.exp (-(q*d n))*f (y+z)|+|f y|)+|d n*r (clip y)| := by
        gcongr
        exact abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        gcongr
        · exact hbound _
        · exact hbound _
        · simpa only [Real.norm_eq_abs] using hL _ (hc y)
  have hB (ω : Ω) (hω : ω ∈ W) :
      |∫ ω', F (Y s ω) (X.X (t-s) ω') ∂P| ≤ d n * ε := by
    have hy : Y s ω ∈ Icc δ R := hprefix ω s hω
    have hclip : clip (Y s ω) = Y s ω := by
      simp [clip,min_eq_right hy.2,max_eq_right hy.1]
    have hfg : f (Y s ω) = g (Y s ω) := by
      dsimp [f]
      rw [min_eq_left (by linarith [hy.2])]
    have hXm : Measurable (X.X (t-s)) := (X.adapted _).mono (𝓕.le _) le_rfl
    have hfi : Integrable (fun ω' => f (Y s ω+X.X (t-s) ω')) P :=
      (integrable_const (μ := P) M).mono'
        (hf.measurable.comp (measurable_const.add hXm)).aestronglyMeasurable
        (Eventually.of_forall (fun ω' => by simpa only [Real.norm_eq_abs] using hbound _))
    dsimp [F]
    rw [integral_const_mul]
    have hf1 : Integrable (fun a => Real.exp (-(q*d n))*f (Y s ω+X.X (t-s) a)) P :=
      hfi.const_mul _
    have hf2 : Integrable (fun a => Real.exp (-(q*d n))*f (Y s ω+X.X (t-s) a) -
        f (Y s ω)) P := hf1.sub (integrable_const _)
    rw [integral_sub hf2 (integrable_const (d n*r (clip (Y s ω)))),
      integral_sub hf1 (integrable_const (f (Y s ω))), integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul, hclip, hfg, abs_mul,abs_of_nonneg hEs]
    rw [hdt]
    have h := hn (Y s ω) hy
    change |Real.exp (-(q*d n))*(∫ ω', f (Y s ω+X.X (d n).toNNReal ω') ∂P) -
      g (Y s ω) - d n*r (Y s ω)| ≤ d n*ε at h
    exact (mul_le_mul_of_nonneg_left h hEs).trans
      (by simpa using mul_le_mul_of_nonneg_right hEs1 (mul_nonneg (hdpos n).le hε.le))
  have hbound' := avram_locmoll_predictable_masked_kernel_bias X s t hst (Y s) hY W hW
    F hF _ (d n*ε) hFB (mul_nonneg (hdpos n).le hε.le) hB
  rw [← integral_sub (hI n i).1 (hI n i).2]
  have heq : (fun ω => A n i ω-B n i ω) =
      fun ω => W.indicator (fun ω' => F (Y s ω') (X.X t ω'-X.X s ω')) ω := by
    funext ω
    by_cases h : ω ∈ W
    · have h' : s < θ ω := h
      change (if s < θ ω then E t*f (x+X.X t ω-rightLimit D s ω) -
        E s*f (Y s ω) else 0) - (if s < θ ω then d n*E s*r (Y s ω) else 0) =
        W.indicator (fun ω' => F (Y s ω') (X.X t ω'-X.X s ω')) ω
      rw [if_pos h',if_pos h',Set.indicator_of_mem h]
      have hc' : clip (Y s ω) = Y s ω := by
        have hy : Y s ω ∈ Icc δ R := hprefix ω s h'
        simp [clip,min_eq_right hy.2,max_eq_right hy.1]
      dsimp [F]
      rw [hc',hEt]
      have hstate : Y s ω + (X.X t ω-X.X s ω) =
          x+X.X t ω-rightLimit D s ω := by dsimp [Y]; ring
      rw [hstate]
      ring
    · have h' : ¬ s < θ ω := h
      change (if s < θ ω then _ else 0) - (if s < θ ω then _ else 0) =
        W.indicator (fun ω' => F (Y s ω') (X.X t ω'-X.X s ω')) ω
      simp [h',Set.indicator_of_notMem h]
  rw [heq]
  exact hbound'
