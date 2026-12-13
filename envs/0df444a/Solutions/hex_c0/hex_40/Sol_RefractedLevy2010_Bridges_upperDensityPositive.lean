-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperDensityPositive
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:26:39.099098+00:00
-- url     : https://prove2.me/submissions/62ba625b-fba6-4791-9b02-0d200e2cdd79
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_1d.hex_c2.Thm_RefractedLevy2010_theorem6_band
import Theorems.hex_05.hex_6b.Thm_RefractedLevy2010_Bridges_refractedSpatialShift
import Theorems.hex_99.hex_f4.Thm_RefractedLevy2010_Bridges_refractedKernelTranslation
import Theorems.hex_09.hex_98.Thm_RefractedLevy2010_Bridges_hasDensityTranslateBack
import Theorems.hex_72.hex_38.Thm_RefractedLevy2010_Bridges_occupationDensityLimitLocal
import Theorems.hex_c4.hex_cf.Thm_RefractedLevy2010_Bridges_occupationClockExhaustion
import Theorems.hex_86.hex_33.Thm_RefractedLevy2010_Bridges_upperClockExhaustion
import Theorems.hex_c9.hex_32.Thm_RefractedLevy2010_Bridges_actualTranslatedScaleNumerator
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hxa : x ≤ a) (hba : b ≤ a) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U q (upper U a) (upDensity W V δ b p a x) := by
  letI := X.isProbability
  let c (n : ℕ) : ℝ := (n : ℝ)+(|a|+|b|+|x|+1)
  have hC : Tendsto c atTop atTop :=
    tendsto_atTop_add_const_right atTop (|a|+|b|+|x|+1) tendsto_natCast_atTop_atTop
  have hMc : Monotone c := by
    intro i j hj
    exact add_le_add_left (by exact_mod_cast hj : (i : ℝ) ≤ j) _
  have hc0 (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hcB (n : ℕ) : 0 ≤ c n+b := by
    dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le b,abs_nonneg x,abs_nonneg a]
  have hcX (n : ℕ) : 0 ≤ x+c n := by
    dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le x,abs_nonneg b,abs_nonneg a]
  have hca (n : ℕ) : 0 < a+c n := by
    dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le a,abs_nonneg b,abs_nonneg x]
  let T := upper U a
  let Kn (n : ℕ) := lower U (-c n)
  let Tn (n : ℕ) (ω : Ω) := min (T ω) (Kn n ω)
  let U' (t : ℝ≥0) (ω : Ω) := -U t ω
  have hK (n : ℕ) (ω : Ω) : upper U' (c n) ω = Kn n ω := by
    have he (t : ℝ≥0) : c n < U' t ω ↔ U t ω < -c n := by
      dsimp [U']; constructor <;> intro H <;> linarith
    simp only [Kn,lower,upper,he]
  have hUR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => U' s ω) (Ici t) t :=
    (hU.2.1.2.1 ω t).neg
  have hUL (ω : Ω) (t : ℝ≥0) (ht : 0 < t) : ∃ v, Tendsto (fun s => U' s ω) (𝓝[<] t) (𝓝 v) := by
    obtain ⟨v,hv⟩ := hU.2.1.2.2 ω t ht
    exact ⟨-v,hv.neg⟩
  obtain ⟨hm,hS⟩ := Bridges.upperClockExhaustion U' hUR hUL c hMc hC T
  simp only [hK] at hm hS
  have hTs : IsStoppingTime 𝓕 T := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  have hTnm (n : ℕ) : Measurable (Tn n) := by
    have h := hTs.min (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 (-c n)).2
    exact h.measurable.mono h.measurableSpace_le le_rfl
  have hOL := Bridges.occupationClockExhaustion P U hU.2.1.1 q Tn T hTnm hm hS
  let F (n : ℕ) (y : ℝ) := bandDensity W V δ (b+c n) (a+c n) (x+c n) (y+c n)
  have hD (n : ℕ) : HasDensity P U q (Tn n) (F n) := by
    let Z (t : ℝ≥0) (ω : Ω) := U t ω+c n
    have hZ := Bridges.refractedSpatialShift X δ b x (c n) U hU
    have hZa : upper Z (a+c n) = T := (hZ.2.1 a).1
    have hZl : lower Z 0 = Kn n := by simpa only [neg_add_cancel,Kn] using (hZ.2.1 (-c n)).2
    have h := RefractedLevy2010.theorem6_band X hcomplete δ hδ (b+c n) (x+c n) Z hZ.1 q hq.le W V hW hV
      (a+c n) (hca n) (hcX n) (by linarith) (by simpa only [add_comm] using hcB n) (by linarith)
    rw [hZa,hZl] at h
    have hTm' : (fun ω => min (Kn n ω) (T ω)) = Tn n := by funext ω; exact min_comm _ _
    rw [hTm'] at h
    exact Bridges.hasDensityTranslateBack P U Z q (Tn n) (c n) _ h (hZ.2.2 q (Tn n))
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hWc (n : ℕ) := Bridges.scalePositiveOnInterior X hXno q hq.le W hW _ (hc0 n)
  have hNumer := Bridges.actualTranslatedScaleNumerator X δ b q p hδ hq hp W V hW hV c hC hc0 hcB
  have hVp := (Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).2.2
  have hp0 := hp.1.1
  have hha : 0 < h V δ b p a := by
    unfold h
    exact (Real.exp_pos _).trans_le (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hδ.1.le hp0) (intervalIntegral.integral_nonneg hba fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (hVp _))))
  let R (n : ℕ) := w W V δ (b+c n) (x+c n) 0/w W V δ (b+c n) (a+c n) 0
  let R₀ := h V δ b p x/h V δ b p a
  have hRat : Tendsto R atTop (𝓝 R₀) :=
    ((hNumer x).div (hNumer a) hha.ne').congr (fun n => div_div_div_cancel_right₀ (hWc n).ne' _ _)
  have hFE (n : ℕ) (y : ℝ) :
      F n y = if 0 ≤ y+c n ∧ y ≤ a then R n*kernel W V δ b a y-kernel W V δ b x y else 0 := by
    simp only [F,bandDensity,add_le_add_iff_right,R,
      (Bridges.refractedKernelTranslation W V δ b a y (c n)).2,
      (Bridges.refractedKernelTranslation W V δ b x y (c n)).2]
  have hPt (y : ℝ) : Tendsto (fun n => F n y) atTop (𝓝 (upDensity W V δ b p a x y)) := by
    by_cases hy : y ≤ a
    · rw [upDensity,if_pos hy]
      refine ((hRat.mul_const (kernel W V δ b a y)).sub_const (kernel W V δ b x y)).congr' ?_
      filter_upwards [(tendsto_atTop.mp hC) (-y)] with n hn
      rw [hFE,if_pos ⟨(by linarith),hy⟩]
    · simpa only [hFE,upDensity,hy,and_false,if_false] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hBd (l u : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u, F n y ≤ C := by
    let d := |a|+|b|+|x|+|l|+1
    have hda : 0 ≤ a+d := by dsimp [d]; linarith [neg_abs_le a,abs_nonneg b,abs_nonneg x,abs_nonneg l]
    have hdb : 0 ≤ b+d := by dsimp [d]; linarith [neg_abs_le b,abs_nonneg a,abs_nonneg x,abs_nonneg l]
    have hdx : 0 ≤ x+d := by dsimp [d]; linarith [neg_abs_le x,abs_nonneg b,abs_nonneg a,abs_nonneg l]
    let M := W (a+d)+(1+δ*W (a+d))*V (a+d)
    let A := |R₀|+1
    have hM : 0 ≤ M := add_nonneg (hW.2.1 _ hda)
      (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hδ.1.le (hW.2.1 _ hda))) (hVp _))
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨A*M,mul_nonneg hA hM,?_⟩
    filter_upwards [(tendsto_order.mp hRat.abs).2 A (by dsimp [A]; linarith)] with n hn
    intro y hy
    rw [hFE]
    split_ifs with h
    · have hdy : 0 ≤ y+d := by dsimp [d]; linarith [hy.1,neg_abs_le l,abs_nonneg x,abs_nonneg b,abs_nonneg a]
      have hz (t : ℝ) (ht : 0 ≤ t+d) (hta : t ≤ a) :
          0 ≤ kernel W V δ b t y ∧ kernel W V δ b t y ≤ M := by
        rw [← (Bridges.refractedKernelTranslation W V δ b t y d).2]
        exact (Bridges.refractedKernelBandShape X hXno q δ (b+d) (t+d) (a+d)
          hq.le hδ.1.le hdb ht (by linarith) W V hW hV).2.2.1 (y+d) ⟨hdy,by linarith [h.2]⟩
      have ha := hz a hda le_rfl
      exact (sub_le_self _ (hz x hdx hxa).1).trans (mul_le_mul ((le_abs_self (R n)).trans hn.le)
        ha.2 ha.1 hA)
    · exact mul_nonneg hA hM
  exact Bridges.occupationDensityLimitLocal P U hU.2.1.1 T hTm Tn q F _ hD hPt hBd hOL
