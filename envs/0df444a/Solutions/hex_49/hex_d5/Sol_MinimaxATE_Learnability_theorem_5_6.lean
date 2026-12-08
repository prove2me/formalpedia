-- Prove2me | solution 1 for MinimaxATE.Learnability.theorem_5_6
-- status  : ACCEPTED   (disprove)
-- author  : @pets
-- created : 2026-12-08T03:38:42.878258+00:00
-- url     : https://prove2.me/submissions/e4ae811a-f7ae-4dee-90c0-c067f7dcf7ef

import Definitions.hex_ac.hex_3b.Def_MinimaxATE_Learnability_FatDims
import Definitions.hex_89.hex_fd.Def_MinimaxATE_Learnability_SampleComplexity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

section LowerRateProofPart0
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
noncomputable section

universe u

namespace MinimaxATE.Learnability

abbrev InvisibleX := ULift.{u} ℕ

def invisibleP : Set (InvisibleX.{u} → ℝ) :=
  {p | ∀ k, p k = 1/4 ∨ p k = 3/4}

def invisibleM : Set (InvisibleX.{u} → ℝ) :=
  {m | ∀ k, m k = 0 ∨ m k = 1}

theorem invisibleP_range : ∀ p ∈ invisibleP.{u}, ∀ k, p k ∈ Icc (1/4:ℝ) (1-1/4) := by
  intro p hp k
  rcases hp k with h | h <;> rw [h] <;> norm_num

theorem invisibleM_range : ∀ m ∈ invisibleM.{u}, ∀ k, m k ∈ Icc (0:ℝ) 1 := by
  intro m hm k
  rcases hm k with h | h <;> rw [h] <;> norm_num

/-- The complexity calculation sees the underlying points, not the
sigma-algebra. In particular these classes shatter every finite set. -/
theorem invisible_shatters (n : ℕ) :
    MutShatters invisibleP.{u} invisibleM.{u} (1/4) (1/2) (fun i : Fin n => (ULift.up i.val : InvisibleX.{u})) := by
  classical
  refine ⟨fun _ => 1/2,fun _ => 1/2,?_⟩
  intro b
  let label := fun k : ℕ => if hk : k<n then b ⟨k,hk⟩ else false
  let p := fun k : InvisibleX.{u} => if label k.down then (3/4:ℝ) else 1/4
  let m := fun k : InvisibleX.{u} => if label k.down then (1:ℝ) else 0
  refine ⟨p,?_,m,?_,?_⟩
  · intro k; change p k = _ ∨ p k = _
    dsimp [p]; split <;> simp
  · intro k; change m k = _ ∨ m k = _
    dsimp [m]; split <;> simp
  · intro i
    have hl : label i.val = b i := dif_pos i.isLt
    simp only [p,m,hl]
    cases b i <;> norm_num [BartlettNN.Margin.pm]

theorem invisible_fat_top : mutFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) = ⊤ := by
  have hh (n : ℕ) : (n:ℕ∞) ≤ mutFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) := by
    unfold mutFat
    exact le_iSup_of_le n (le_iSup_of_le (fun i : Fin n => (ULift.up i.val : InvisibleX.{u}))
      (le_iSup_of_le ⟨fun _ _ h => Fin.ext (congrArg ULift.down h),invisible_shatters n⟩ le_rfl))
  by_contra h
  obtain ⟨k,hk⟩ := ENat.exists_nat_gt h
  exact hk.not_ge (hh k)

section InvisibleSpace

local instance invisibleSpace : MeasurableSpace InvisibleX.{u} := ⊥

theorem invisible_sigma : sigmaX InvisibleX.{u} = ⊥ := MeasurableSpace.comap_bot

def treat (w : FullData InvisibleX.{u}) : Bool := w.2.1
def pair (w : FullData InvisibleX.{u}) : ℝ × ℝ := w.2.2
def pot₀ (w : FullData InvisibleX.{u}) : ℝ := w.2.2.1
def pot₁ (w : FullData InvisibleX.{u}) : ℝ := w.2.2.2

theorem treat_meas : Measurable treat := by unfold treat; fun_prop
theorem pair_meas : Measurable pair := by unfold pair; fun_prop
theorem pot₀_meas : Measurable pot₀ := by unfold pot₀; fun_prop
theorem pot₁_meas : Measurable pot₁ := by unfold pot₁; fun_prop

theorem invisible_unconfounded_indep (D : Study InvisibleX.{u}) (hD : Unconfounded D) :
    treat ⟂ᵢ[(D : Measure (FullData InvisibleX.{u}))] pair := by
  classical
  let ν : Measure (FullData InvisibleX.{u}) := D
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  let C := treat ⁻¹' A
  let E := pair ⁻¹' B
  have hc : MeasurableSet C := treat_meas hA
  have he : MeasurableSet E := pair_meas hB
  have h := hD A B hB
  change condExp (sigmaX InvisibleX.{u}) ν (fun w => C.indicator (fun _ => (1:ℝ)) w *
      E.indicator (fun _ => (1:ℝ)) w) =ᵐ[ν]
      fun w => condExp (sigmaX InvisibleX.{u}) ν (C.indicator (fun _ => (1:ℝ))) w *
        condExp (sigmaX InvisibleX.{u}) ν (E.indicator (fun _ => (1:ℝ))) w at h
  have hi : (fun w => C.indicator (fun _ => (1:ℝ)) w * E.indicator (fun _ => (1:ℝ)) w) =
      (C∩E).indicator (fun _ => (1:ℝ)) := by
    funext w
    by_cases hw : w ∈ C <;> by_cases hw' : w ∈ E <;> simp [hw,hw']
  rw [hi,invisible_sigma,condExp_bot,condExp_bot,condExp_bot] at h
  obtain ⟨w,hw⟩ := h.exists
  change (∫ w, (C∩E).indicator (fun _ => (1:ℝ)) w ∂ν) =
    (∫ w, C.indicator (fun _ => (1:ℝ)) w ∂ν)*(∫ w, E.indicator (fun _ => (1:ℝ)) w ∂ν) at hw
  change (∫ w, (C∩E).indicator (1 : FullData InvisibleX.{u} → ℝ) w ∂ν) =
    (∫ w, C.indicator (1 : FullData InvisibleX.{u} → ℝ) w ∂ν)*(∫ w, E.indicator (1 : FullData InvisibleX.{u} → ℝ) w ∂ν) at hw
  rw [integral_indicator_one (hc.inter he),integral_indicator_one hc,integral_indicator_one he] at hw
  change ν (C∩E) = ν C*ν E
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _))).mp
  rw [ENNReal.toReal_mul]
  exact hw

def obsT (w : Obs InvisibleX.{u}) : ℝ := if w.2.1 then 1 else 0
def obsY₁ (w : Obs InvisibleX.{u}) : ℝ := if w.2.1 then w.2.2 else 0
def obsY₀ (w : Obs InvisibleX.{u}) : ℝ := if w.2.1 then 0 else w.2.2

theorem invisible_observe_meas : Measurable (observe (X := InvisibleX.{u})) := by
  unfold observe yObs
  have hT : Measurable (fun w : FullData InvisibleX.{u} => w.2.1) := treat_meas
  exact measurable_fst.prodMk (hT.prodMk
    (Measurable.ite (measurableSet_eq_fun hT measurable_const) pot₁_meas pot₀_meas))

theorem obsT_set : MeasurableSet {w : Obs InvisibleX.{u} | w.2.1 = true} :=
  measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const

theorem obsT_meas : Measurable obsT := Measurable.ite obsT_set measurable_const measurable_const
theorem obsY₁_meas : Measurable obsY₁ := Measurable.ite obsT_set (measurable_snd.comp measurable_snd) measurable_const
theorem obsY₀_meas : Measurable obsY₀ := Measurable.ite obsT_set measurable_const (measurable_snd.comp measurable_snd)

theorem invisible_observed_prob (D : Study InvisibleX.{u}) : IsProbabilityMeasure (observedLaw D) := by
  unfold observedLaw
  exact Measure.isProbabilityMeasure_map invisible_observe_meas.aemeasurable

def armP (D : Study InvisibleX.{u}) : ℝ := ∫ w, tInd w ∂(D : Measure (FullData InvisibleX.{u}))
def armMean₀ (D : Study InvisibleX.{u}) : ℝ := ∫ w, pot₀ w ∂(D : Measure (FullData InvisibleX.{u}))
def armMean₁ (D : Study InvisibleX.{u}) : ℝ := ∫ w, pot₁ w ∂(D : Measure (FullData InvisibleX.{u}))

theorem invisible_propensity_constant (D : Study InvisibleX.{u}) :
    propensityAtX D = fun _ => armP D := by
  rw [propensityAtX,invisible_sigma,condExp_bot]
  rfl

theorem invisible_armP_two_values (D : Study InvisibleX.{u}) (hD : D ∈ DClass invisibleP.{u} invisibleM.{u} (1/4)) :
    armP D = 1/4 ∨ armP D = 3/4 := by
  obtain ⟨p,hp,m₀,hm₀,m₁,hm₁,hr⟩ := hD.2.2.2
  obtain ⟨w,hw⟩ := hr.1.exists
  rw [invisible_propensity_constant] at hw
  change p w.1 = armP D at hw
  rw [← hw]
  exact hp _

theorem integrable_unit {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (h : ∀ᵐ w ∂ν, f w ∈ Icc (0:ℝ) 1) :
    Integrable f ν := by
  apply Integrable.mono' (integrable_const (1:ℝ)) hf.aestronglyMeasurable
  filter_upwards [h] with w hw
  simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2

theorem invisible_ate_identification (D : Study InvisibleX.{u}) (hu : Unconfounded D) (hb : OutcomesInUnit D) :
    (∫ w, obsT w ∂observedLaw D) = armP D ∧
    (∫ w, obsY₁ w ∂observedLaw D) = armP D*armMean₁ D ∧
    (∫ w, obsY₀ w ∂observedLaw D) = (1-armP D)*armMean₀ D ∧
    ate D = armMean₁ D-armMean₀ D := by
  let ν : Measure (FullData InvisibleX.{u}) := D
  have hi := invisible_unconfounded_indep D hu
  let T₁ := fun t : Bool => if t then (1:ℝ) else 0
  let T₀ := fun t : Bool => if t then (0:ℝ) else 1
  have hT₁ : Measurable T₁ := measurable_of_countable _
  have hT₀ : Measurable T₀ := measurable_of_countable _
  have hi₁ := (hi.comp hT₁ (measurable_snd : Measurable (Prod.snd : ℝ×ℝ → ℝ))).integral_fun_mul_eq_mul_integral
      ((hT₁.comp treat_meas).aestronglyMeasurable) pot₁_meas.aestronglyMeasurable
  have hi₀ := (hi.comp hT₀ (measurable_fst : Measurable (Prod.fst : ℝ×ℝ → ℝ))).integral_fun_mul_eq_mul_integral
      ((hT₀.comp treat_meas).aestronglyMeasurable) pot₀_meas.aestronglyMeasurable
  have h₀I : Integrable pot₀ ν := integrable_unit pot₀_meas (hb.mono fun _ h => h.1)
  have h₁I : Integrable pot₁ ν := integrable_unit pot₁_meas (hb.mono fun _ h => h.2)
  have hTI : Integrable (T₁ ∘ treat) ν := integrable_unit
    (hT₁.comp treat_meas) (ae_of_all _ (by intro w; cases he : treat w <;> norm_num [T₁,he]))
  have hT : ∫ w, T₀ (treat w) ∂ν = 1-armP D := by
    have he (w : FullData InvisibleX.{u}) : T₀ (treat w) = 1-T₁ (treat w) := by cases he : treat w <;> norm_num [T₀,T₁,he]
    simp_rw [he]
    have hTI' : Integrable (fun w => T₁ (treat w)) ν := hTI
    rw [integral_sub (integrable_const _) hTI']
    simp [armP,measureReal_def]
    rfl
  have hE₁ (w : FullData InvisibleX.{u}) : obsY₁ (observe w) = T₁ (treat w)*pot₁ w := by
    cases he : w.2.1 <;> simp [T₁,treat,pot₁,obsY₁,observe,yObs,he]
  have hE₀ (w : FullData InvisibleX.{u}) : obsY₀ (observe w) = T₀ (treat w)*pot₀ w := by
    cases he : w.2.1 <;> simp [T₀,treat,pot₀,obsY₀,observe,yObs,he]
  unfold observedLaw
  rw [integral_map invisible_observe_meas.aemeasurable obsT_meas.aestronglyMeasurable,
    integral_map invisible_observe_meas.aemeasurable obsY₁_meas.aestronglyMeasurable,
    integral_map invisible_observe_meas.aemeasurable obsY₀_meas.aestronglyMeasurable]
  simp_rw [hE₁,hE₀]
  refine ⟨rfl,?_,?_,?_⟩
  · exact hi₁
  · rw [show (∫ w,T₀ (treat w)*pot₀ w ∂ν) = (∫ w,T₀ (treat w) ∂ν)*armMean₀ D from hi₀,hT]
  · exact integral_sub h₁I h₀I

end InvisibleSpace
end MinimaxATE.Learnability



noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set
namespace MinimaxATE.Learnability

def plainMean {Ω : Type*} (f : Ω → ℝ) (n : ℕ) (xs : Fin n → Ω) : ℝ :=
  (∑ i, f (xs i))/(n:ℝ)

theorem plainMean_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (plainMean f n) := by
  unfold plainMean
  fun_prop

theorem plainMean_memLp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : MemLp f 2 ν) (n : ℕ) :
    MemLp (plainMean f n) 2 (Measure.pi (fun _ : Fin n => ν)) := by
  have h := memLp_finsetSum Finset.univ (fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) i))
  change MemLp (fun xs => (∑ i, f (xs i)) / (n : ℝ)) 2 (Measure.pi (fun _ : Fin n => ν))
  simpa only [div_eq_mul_inv, mul_comm, Function.comp_def, Function.eval] using h.const_mul (n : ℝ)⁻¹

theorem plainMean_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Integrable f ν) (n : ℕ) (hn : 0 < n) :
    (∫ xs, plainMean f n xs ∂Measure.pi (fun _ : Fin n => ν)) = ∫ y,f y ∂ν := by
  unfold plainMean
  rw [integral_div]
  rw [integral_finsetSum]
  · have h_each (i : Fin n) : (∫ xs : Fin n → Ω, f (xs i) ∂Measure.pi (fun _ : Fin n => ν)) =
      ∫ y, f y ∂ν :=
      integral_comp_eval (μ := fun _ : Fin n => ν) hf.aestronglyMeasurable
    simp_rw [h_each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn']
  · intro i hi
    exact (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp_of_integrable hf

theorem plainMean_variance {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : MemLp f 2 ν) (n : ℕ) (hn : 0 < n) :
    variance (plainMean f n) (Measure.pi (fun _ : Fin n => ν)) = variance f ν / (n : ℝ) := by
  have he : plainMean f n = fun xs => (n : ℝ)⁻¹ * (∑ i : Fin n, fun ys => f (ys i)) xs := by
    ext xs
    simp [plainMean, div_eq_mul_inv, mul_comm]
  rw [he, variance_const_mul, variance_sum_pi (fun _ => hf)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem simple_chebyshev {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ᵐ w ∂ν, f w ∈ Icc (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (eta : ℝ) (hη : 0 < eta) :
    Measure.pi (fun _ : Fin n => ν)
        {xs | eta ≤ |plainMean f n xs - ∫ w,f w ∂ν|} ≤
      ENNReal.ofReal (1/((n:ℝ)*eta^2)) := by
  have hI := integrable_unit hf hb
  have hm := memLp_of_bounded (a := 0) (b := 1) hb hf.aestronglyMeasurable 2
  have h := meas_ge_le_variance_div_sq (plainMean_memLp hm n) hη
  rw [plainMean_integral hI n hn,plainMean_variance hm n hn] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_div]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hv := variance_le_sq_of_bounded hb hf.aemeasurable
  norm_num at hv
  linarith

section Invisible

local instance invisibleSpace₂ : MeasurableSpace InvisibleX.{u} := ⊥

theorem invisible_obs_bound (D : Study InvisibleX.{u}) (ho : OutcomesInUnit D) :
    (∀ᵐ w ∂observedLaw D, obsT w ∈ Icc (0:ℝ) 1) ∧
    (∀ᵐ w ∂observedLaw D, obsY₁ w ∈ Icc (0:ℝ) 1) ∧
    (∀ᵐ w ∂observedLaw D, obsY₀ w ∈ Icc (0:ℝ) 1) := by
  have hind (f : Obs InvisibleX.{u} → ℝ) (hf : Measurable f) :
      (∀ᵐ w ∂(D : Measure (FullData InvisibleX.{u})), f (observe w) ∈ Icc (0:ℝ) 1) →
      ∀ᵐ w ∂observedLaw D, f w ∈ Icc (0:ℝ) 1 := by
    apply (ae_map_iff invisible_observe_meas.aemeasurable
      (measurableSet_Icc.preimage hf)).2
  refine ⟨hind _ obsT_meas ?_,hind _ obsY₁_meas ?_,hind _ obsY₀_meas ?_⟩
  · exact ae_of_all _ (fun w => by
      cases h : w.2.1 <;> norm_num [obsT, observe,h])
  · filter_upwards [ho] with w hw
    cases h : w.2.1 <;> simp [obsY₁,observe,yObs,h,hw.2] <;> norm_num
  · filter_upwards [ho] with w hw
    cases h : w.2.1 <;> simp [obsY₀,observe,yObs,h,hw.1] <;> norm_num

def invisibleEstimator (n : ℕ) (z : (Fin n → Obs InvisibleX.{u}) × ℝ) : ℝ :=
  let a := plainMean obsT n z.1
  let b := plainMean obsY₁ n z.1
  let c := plainMean obsY₀ n z.1
  if 1/2 ≤ a then (4/3)*b-4*c else 4*b-(4/3)*c

theorem invisible_estimator_meas (n : ℕ) : Measurable (invisibleEstimator.{u} n) := by
  unfold invisibleEstimator
  dsimp only
  have hfst : Measurable (Prod.fst : (Fin n → Obs InvisibleX.{u}) × ℝ → Fin n → Obs InvisibleX.{u}) := measurable_fst
  apply Measurable.ite
  · exact measurableSet_le measurable_const ((plainMean_meas obsT_meas n).comp hfst)
  · have h₁ := (plainMean_meas obsY₁_meas n).comp hfst
    have h₀ := (plainMean_meas obsY₀_meas n).comp hfst
    exact (h₁.const_mul _).sub (h₀.const_mul _)
  · have h₁ := (plainMean_meas obsY₁_meas n).comp hfst
    have h₀ := (plainMean_meas obsY₀_meas n).comp hfst
    exact (h₁.const_mul _).sub (h₀.const_mul _)

theorem invisible_estimator_accuracy (D : Study InvisibleX.{u})
    (hD : D ∈ DClass invisibleP.{u} invisibleM.{u} (1/4)) (n : ℕ)
    (eps : ℝ) (he : 0 < eps) (he1 : eps < 1)
    (z : (Fin n → Obs InvisibleX.{u}) × ℝ)
    (ha : |plainMean obsT n z.1 - ∫ y, obsT y ∂observedLaw D| < eps/16)
    (hb : |plainMean obsY₁ n z.1 - ∫ y, obsY₁ y ∂observedLaw D| < eps/16)
    (hc : |plainMean obsY₀ n z.1 - ∫ y, obsY₀ y ∂observedLaw D| < eps/16) :
    |invisibleEstimator.{u} n z - ate D| ≤ eps := by
  obtain ⟨h0,h1,h2,h3⟩ := invisible_ate_identification D hD.2.1 hD.1
  rw [h0] at ha
  rw [h1] at hb
  rw [h2] at hc
  rw [h3]
  unfold invisibleEstimator
  dsimp only
  rcases invisible_armP_two_values D hD with hq | hq
  · rw [hq] at ha hb hc
    obtain ⟨ha',ha''⟩ := abs_lt.mp ha
    obtain ⟨hb',hb''⟩ := abs_lt.mp hb
    obtain ⟨hc',hc''⟩ := abs_lt.mp hc
    have hh : ¬ (1:ℝ)/2 ≤ plainMean obsT n z.1 := by linarith
    rw [if_neg hh]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hq] at ha hb hc
    obtain ⟨ha',ha''⟩ := abs_lt.mp ha
    obtain ⟨hb',hb''⟩ := abs_lt.mp hb
    obtain ⟨hc',hc''⟩ := abs_lt.mp hc
    have hh : (1:ℝ)/2 ≤ plainMean obsT n z.1 := by linarith
    rw [if_pos hh]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Invisible
end MinimaxATE.Learnability



noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set
namespace MinimaxATE.Learnability

section Invisible

local instance invisibleSpace₃ : MeasurableSpace InvisibleX.{u} := ⊥

theorem invisible_samples_suffice (eps delta : ℝ) (he : 0 < eps) (he1 : eps < 1)
    (hd : 0 < delta) : ∃ n, SampleSuffices invisibleP.{u} invisibleM.{u} (1/4) eps delta n := by
  let eta := eps/16
  have hη : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (3/(delta*eta^2))
  have hdiv : 0 < delta*eta^2 := by positivity
  have hnR : 0 < (n:ℝ) := (div_pos (by norm_num) hdiv).trans hn
  have hn' : 0 < n := by exact_mod_cast hnR
  have hnr : 3 < (n:ℝ)*(delta*eta^2) := (div_lt_iff₀ hdiv).mp hn
  have h3 : 3*(1/((n:ℝ)*eta^2)) ≤ delta := by
    have hh : 3/((n:ℝ)*eta^2) < delta :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hnr])
    calc
      _ = 3/((n:ℝ)*eta^2) := by ring
      _ ≤ _ := hh.le
  refine ⟨n,invisibleEstimator.{u} n,invisible_estimator_meas n,?_⟩
  intro D hD
  letI : IsProbabilityMeasure (observedLaw D) := invisible_observed_prob D
  let ν : Measure (Fin n → Obs InvisibleX.{u}) := Measure.pi (fun _ : Fin n => observedLaw D)
  let A : Set (Fin n → Obs InvisibleX.{u}) := {xs | eta ≤ |plainMean obsT n xs-(∫ y, obsT y ∂observedLaw D)|}
  let B : Set (Fin n → Obs InvisibleX.{u}) := {xs | eta ≤ |plainMean obsY₁ n xs-(∫ y, obsY₁ y ∂observedLaw D)|}
  let C : Set (Fin n → Obs InvisibleX.{u}) := {xs | eta ≤ |plainMean obsY₀ n xs-(∫ y, obsY₀ y ∂observedLaw D)|}
  let K := 1/((n:ℝ)*eta^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨ha,hb,hc⟩ := invisible_obs_bound D hD.1
  have hA : ν A ≤ ENNReal.ofReal K := simple_chebyshev _ _ obsT_meas ha n hn' eta hη
  have hB : ν B ≤ ENNReal.ofReal K := simple_chebyshev _ _ obsY₁_meas hb n hn' eta hη
  have hC : ν C ≤ ENNReal.ofReal K := simple_chebyshev _ _ obsY₀_meas hc n hn' eta hη
  have hsub : {z : (Fin n → Obs InvisibleX.{u}) × ℝ | eps < |invisibleEstimator.{u} n z-ate D|} ⊆
      (A∪B∪C) ×ˢ (univ : Set ℝ) := by
    intro z hz
    refine ⟨?_,mem_univ _⟩
    by_contra h
    have h₀ : z.1 ∉ A := fun ha => h (Or.inl (Or.inl ha))
    have h₁ : z.1 ∉ B := fun hb => h (Or.inl (Or.inr hb))
    have h₂ : z.1 ∉ C := fun hc => h (Or.inr hc)
    exact (not_lt_of_ge (invisible_estimator_accuracy D hD n eps he he1 z
      (lt_of_not_ge h₀) (lt_of_not_ge h₁) (lt_of_not_ge h₂))) hz
  change sampleLaw D n {z | eps < |invisibleEstimator.{u} n z-ate D|} ≤ ENNReal.ofReal delta
  calc
    _ ≤ sampleLaw D n ((A∪B∪C) ×ˢ (univ : Set ℝ)) := measure_mono hsub
    _ = ν (A∪B∪C) := by
      unfold sampleLaw
      rw [Measure.prod_prod]
      have hU : volume.restrict (Icc (0:ℝ) 1) univ = 1 := by
        simp [Measure.restrict_apply,Real.volume_Icc]
      rw [hU,mul_one]
    _ ≤ ν A+ν B+ν C := (measure_union_le (A∪B) C).trans
      (add_le_add_left (measure_union_le A B) _)
    _ ≤ ENNReal.ofReal K+ENNReal.ofReal K+ENNReal.ofReal K := add_le_add (add_le_add hA hB) hC
    _ = ENNReal.ofReal (3*K) := by
      rw [← ENNReal.ofReal_add hK hK,← ENNReal.ofReal_add (add_nonneg hK hK) hK]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal h3

theorem invisible_learnable : Learnable invisibleP.{u} invisibleM.{u} (1/4) := by
  intro eps delta he he1 hd hd1
  obtain ⟨n,hn⟩ := invisible_samples_suffice eps delta he he1 hd
  refine lt_of_le_of_lt ?_ (ENat.coe_lt_top n)
  unfold NATE
  exact iInf_le_of_le n (iInf_le_of_le hn le_rfl)

end Invisible

theorem invisible_counterexample :
    ¬ (∀ {X : Type u} [MeasurableSpace X] (c : ℝ), 0 < c → c < 1/2 →
      ∀ (P M : Set (X → ℝ)), (∀ p ∈ P, ∀ x, p x ∈ Icc c (1-c)) →
        (∀ m ∈ M, ∀ x, m x ∈ Icc (0:ℝ) 1) →
        (Learnable P M c ↔ ∀ κ γ : ℝ, 0 < κ → 0 < γ → mutFat P M κ γ < ⊤)) := by
  intro hh
  letI : MeasurableSpace InvisibleX.{u} := ⊥
  have h := (hh (X := InvisibleX.{u}) (1/4) (by norm_num) (by norm_num) invisibleP.{u} invisibleM.{u}
    invisibleP_range invisibleM_range).mp invisible_learnable
  have hf := h (1/4) (1/2) (by norm_num) (by norm_num)
  rw [invisible_fat_top] at hf
  exact (lt_irrefl _ hf)

end MinimaxATE.Learnability
end
end
end
end LowerRateProofPart0

section LowerRateProofPart1
open Filter Asymptotics
open scoped Topology

namespace MinimaxATE.Learnability

/-- All fixed powers of a shifted log are eventually smaller than any
positive multiple of the sample size. -/
theorem shifted_log_pow_eventually (d : ℝ) (hd : 0 ≤ d) (p : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, Real.log (2*(k:ℝ)+d)^p ≤ a*(k:ℝ) := by
  let c := a/(2+d)
  have hc : 0 < c := by dsimp [c]; positivity
  have H := (isLittleO_log_rpow_rpow_atTop (s := (1:ℝ)) (p:ℝ) one_pos).bound hc
  have hx : Tendsto (fun k : ℕ => 2*(k:ℝ)+d) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ))
    · intro k
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · exact tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually H,eventually_ge_atTop (1:ℕ)] with k h kpos
  have hk : (1:ℝ) ≤ k := by exact_mod_cast kpos
  have hp : (1:ℝ) ≤ 2*(k:ℝ)+d := by linarith
  have hl := Real.log_nonneg hp
  simp only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (show 0 ≤ 2*(k:ℝ)+d by linarith)] at h
  have hb : 2*(k:ℝ)+d ≤ (2+d)*(k:ℝ) := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hk)]
  exact h.trans (by calc
    _ ≤ c*((2+d)*(k:ℝ)) := mul_le_mul_of_nonneg_left hb hc.le
    _ = _ := by dsimp [c]; field_simp)

end MinimaxATE.Learnability
end LowerRateProofPart1

section LowerRateProofPart2
open MeasureTheory Set Filter BartlettNN.Margin
open scoped ENNReal NNReal Topology

namespace MinimaxATE.Learnability

universe u

theorem invisible_sym (n : ℕ) :
    SymShatters invisibleP.{u} invisibleM.{u} (1/4) (1/2) (fun i : Fin n => (ULift.up i.val : InvisibleX.{u})) := by
  classical
  refine ⟨fun _ => 1/2,fun _ => 1/2,fun _ => 1/4,fun _ => 1/2,fun _ => ⟨le_rfl,le_rfl⟩,?_⟩
  intro b
  let label := fun k : ℕ => if hk : k<n then b ⟨k,hk⟩ else false
  let p := fun k : InvisibleX.{u} => if label k.down then (3/4:ℝ) else 1/4
  let m := fun k : InvisibleX.{u} => if label k.down then (1:ℝ) else 0
  refine ⟨p,?_,m,?_,?_⟩
  · intro k; change p k = _ ∨ p k = _
    dsimp [p]; split <;> simp
  · intro k; change m k = _ ∨ m k = _
    dsimp [m]; split <;> simp
  · intro i
    have hl : label i.val = b i := dif_pos i.isLt
    simp only [p,m,hl]
    cases b i <;> norm_num [pm]

theorem invisible_sym_top : symFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) = ⊤ := by
  have hh (n : ℕ) : (n:ℕ∞) ≤ symFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) := by
    unfold symFat
    exact le_iSup_of_le n (le_iSup_of_le (fun i : Fin n => (ULift.up i.val : InvisibleX.{u}))
      (le_iSup_of_le ⟨fun _ _ h => Fin.ext (congrArg ULift.down h),invisible_sym n⟩ le_rfl))
  by_contra h
  obtain ⟨k,hk⟩ := ENat.exists_nat_gt h
  exact hk.not_ge (hh k)

theorem invisible_approx_top : approxSymFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) 0 0 = ⊤ := by
  have hh (n : ℕ) : (n:ℕ∞) ≤ approxSymFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) 0 0 := by
    unfold approxSymFat
    refine le_iSup_of_le n (le_iSup_of_le (fun i : Fin n => (ULift.up i.val : InvisibleX.{u}))
      (le_iSup_of_le ⟨fun _ _ h => Fin.ext (congrArg ULift.down h),?_⟩ le_rfl))
    obtain ⟨a,r,d,e,h,hs⟩ := invisible_sym.{u} n
    refine ⟨a,r,d,e,h,fun s => ?_⟩
    obtain ⟨p,hp,m,hm,hw⟩ := hs s
    exact ⟨p,hp,m,hm,fun i => by simp [(hw i).1,(hw i).2]⟩
  by_contra h
  obtain ⟨k,hk⟩ := ENat.exists_nat_gt h
  exact hk.not_ge (hh k)

local instance invisibleSpaceRate : MeasurableSpace InvisibleX.{u} := ⊥

/-- At fixed margins in the invisible-covariate counterexample, increasing
k can satisfy both prerequisites of the putative sample lower bound while
a fixed n already reaches strictly smaller risk than that bound. -/
theorem invisible_risk_gap {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) :
    ∃ (ε : ℝ) (k n : ℕ) (f : (Fin n → Obs InvisibleX.{u}) × ℝ → ℝ),
      0 < ε ∧ ε < b*(1/4)*(1/2) ∧ 1 ≤ k ∧
      (n:ℝ) ≤ a*((1/4)*(1/2)/ε)*((k:ℝ)/Real.log (2*(k:ℝ))) ∧ Measurable f ∧
      (⨆ D ∈ DClass invisibleP.{u} invisibleM.{u} (1/4), failureProb D n f ε) <
        ENNReal.ofReal (1/4 - A*Real.log (2*(k:ℝ))^2/((1/4)^2*(1/2)*(k:ℝ))) := by
  let ε := min (1/16:ℝ) (b/16)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have heb : ε < b*(1/4)*(1/2) := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨n,f,hf,herr⟩ := invisible_samples_suffice.{u} ε (1/16) he he' (by norm_num)
  let t := a*(1/4)*(1/2)/ε/((n:ℝ)+1)
  have ht : 0 < t := by dsimp [t]; positivity
  let s := ((1/4:ℝ)^2*(1/2))/(8*A)
  have hs : 0 < s := by dsimp [s]; positivity
  have El := shifted_log_pow_eventually 0 le_rfl 1 ht
  have Es := shifted_log_pow_eventually 0 le_rfl 2 hs
  obtain ⟨k,⟨hlog,hlog2⟩,hk⟩ := ((El.and Es).and (eventually_ge_atTop (1:ℕ))).exists
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  have hl : 0 < Real.log (2*(k:ℝ)) := Real.log_pos (by linarith)
  simp only [add_zero,pow_one] at hlog
  simp only [add_zero] at hlog2
  have hn : (n:ℝ) ≤ a*((1/4)*(1/2)/ε)*((k:ℝ)/Real.log (2*(k:ℝ))) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hl).mpr
    calc
      (n:ℝ) * Real.log (2*(k:ℝ)) ≤ ((n:ℝ)+1) * (t*(k:ℝ)) :=
        mul_le_mul (by linarith) hlog hl.le (by positivity)
      _ = _ := by dsimp [t]; field_simp <;> ring
  have hq : A*Real.log (2*(k:ℝ))^2/((1/4)^2*(1/2)*(k:ℝ)) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      A*Real.log (2*(k:ℝ))^2 ≤ A*(s*(k:ℝ)) := mul_le_mul_of_nonneg_left hlog2 hA.le
      _ = _ := by dsimp [s]; field_simp
  have Hsup : (⨆ D ∈ DClass invisibleP.{u} invisibleM.{u} (1/4), failureProb D n f ε) ≤
      ENNReal.ofReal (1/16:ℝ) :=
    iSup_le fun D => iSup_le fun hD => herr D hD
  exact ⟨ε,k,n,f,he,heb,hk,hn,hf,Hsup.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))⟩

end MinimaxATE.Learnability
end LowerRateProofPart2

section LowerRateProofPart3
open MeasureTheory Set
open scoped ENNReal NNReal

namespace MinimaxATE.Learnability

universe u

theorem invisible_rate51_disproof :
    ¬ (∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∃ A a b : ℝ, 0 < A ∧ 0 < a ∧ 0 < b ∧
    ∀ (X : Type u) [MeasurableSpace X] (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (κ γ : ℝ), 0 < κ → 0 < γ →
    ∀ (k : ℕ), 1 ≤ k → (k : ℕ∞) < symFat P M κ γ →
    ∀ (ε : ℝ), 0 < ε → ε < b * κ * γ →
    ∀ (n : ℕ), (n : ℝ) ≤ a * (κ * γ / ε) * ((k : ℝ) / Real.log (2 * k)) →
    ∀ τhat : (Fin n → Obs X) × ℝ → ℝ, Measurable τhat →
      ENNReal.ofReal (1 / 4 - A * Real.log (2 * k) ^ 2 / (κ ^ 2 * γ * k)) ≤
        ⨆ D ∈ DClass P M c, failureProb D n τhat ε) := by
  intro H
  obtain ⟨A,a,b,hA,ha,hb,h⟩ := H (1/4) (by norm_num) (by norm_num)
  letI : MeasurableSpace InvisibleX.{u} := ⊥
  obtain ⟨ε,k,n,f,hε,hεb,hk,hn,hf,hgap⟩ := invisible_risk_gap.{u} hA ha hb
  have hk' : (k : ℕ∞) < symFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) := by
    rw [invisible_sym_top]; exact ENat.natCast_lt_top _
  have bad := h InvisibleX.{u} invisibleP.{u} invisibleM.{u} invisibleP_range invisibleM_range
    (1/4) (1/2) (by norm_num) (by norm_num) k hk hk' ε hε hεb n hn f hf
  exact hgap.not_ge bad

theorem invisible_rate56_disproof :
    ¬ (∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∃ A a b : ℝ, 0 < A ∧ 0 < a ∧ 0 < b ∧
    ∀ (X : Type u) [MeasurableSpace X] (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (κ γ : ℝ), 0 < κ → 0 < γ → ∀ (εP εM : ℝ), 0 ≤ εP → 0 ≤ εM →
    ∀ (k : ℕ), 1 ≤ k → (k : ℕ∞) < approxSymFat P M κ γ εP εM →
    ∀ (ε : ℝ), 0 < ε → ε + 2 * εM < b * κ * γ →
    ∀ (n : ℕ), (n : ℝ) ≤ a * (κ * γ / (ε + 2 * εM)) * ((k : ℝ) / Real.log (2 * k)) →
    ∀ τhat : (Fin n → Obs X) × ℝ → ℝ, Measurable τhat →
      ENNReal.ofReal (1 / 4 - A * Real.log (2 * k) ^ 2 / (κ ^ 2 * γ * k) - n * (εP + εM)) ≤
        ⨆ D ∈ DClass P M c, failureProb D n τhat ε) := by
  intro H
  obtain ⟨A,a,b,hA,ha,hb,h⟩ := H (1/4) (by norm_num) (by norm_num)
  letI : MeasurableSpace InvisibleX.{u} := ⊥
  obtain ⟨ε,k,n,f,hε,hεb,hk,hn,hf,hgap⟩ := invisible_risk_gap.{u} hA ha hb
  have hk' : (k : ℕ∞) < approxSymFat invisibleP.{u} invisibleM.{u} (1/4) (1/2) 0 0 := by
    rw [invisible_approx_top]; exact ENat.natCast_lt_top _
  have bad := h InvisibleX.{u} invisibleP.{u} invisibleM.{u} invisibleP_range invisibleM_range
    (1/4) (1/2) (by norm_num) (by norm_num) 0 0 le_rfl le_rfl k hk hk' ε hε
    (by simpa using hεb) n (by simpa using hn) f hf
  simp only [add_zero,mul_zero,sub_zero] at bad
  exact hgap.not_ge bad

end MinimaxATE.Learnability
end LowerRateProofPart3


open MinimaxATE.Learnability
open MeasureTheory
open scoped ENNReal NNReal

theorem solution : ¬ (∀ (c : ℝ), 0 < c → c < 1 / 2 →
    ∃ A a b : ℝ, 0 < A ∧ 0 < a ∧ 0 < b ∧
    ∀ (X : Type 0) [MeasurableSpace X] (P M : Set (X → ℝ)),
      (∀ p ∈ P, ∀ x, p x ∈ Set.Icc c (1 - c)) → (∀ m ∈ M, ∀ x, m x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (κ γ : ℝ), 0 < κ → 0 < γ → ∀ (εP εM : ℝ), 0 ≤ εP → 0 ≤ εM →
    ∀ (k : ℕ), 1 ≤ k → (k : ℕ∞) < approxSymFat P M κ γ εP εM →
    ∀ (ε : ℝ), 0 < ε → ε + 2 * εM < b * κ * γ →
    ∀ (n : ℕ), (n : ℝ) ≤ a * (κ * γ / (ε + 2 * εM)) * ((k : ℝ) / Real.log (2 * k)) →
    ∀ τhat : (Fin n → Obs X) × ℝ → ℝ, Measurable τhat →
      ENNReal.ofReal (1 / 4 - A * Real.log (2 * k) ^ 2 / (κ ^ 2 * γ * k) - n * (εP + εM)) ≤
        ⨆ D ∈ DClass P M c, failureProb D n τhat ε) := invisible_rate56_disproof.{0}
#print axioms solution
