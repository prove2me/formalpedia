-- Prove2me | solution 1 for IncoherentPurity.Adaptive.spike_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:30.985104+00:00
-- url     : https://prove2.me/submissions/1cbff97c-36bd-4433-8ef5-f17cfbd04728

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace SpikeAux

variable {d : ℕ}

/-- diagonal state -/
def diagOp (p : Fin d → ℝ) : Op d := Matrix.diagonal (fun j => ((p j : ℝ) : ℂ))

lemma diagOp_density (p : Fin d → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    ProjectiveMeasurementEquilibration.IsDensityMatrix (diagOp p) := by
  refine ⟨?_, ?_⟩
  · unfold diagOp
    rw [Matrix.posSemidef_diagonal_iff]
    intro j; exact_mod_cast hp j
  · unfold diagOp; rw [Matrix.trace_diagonal]; exact_mod_cast hs

lemma diagOp_trace_mul_re (p : Fin d → ℝ) (E : Op d) :
    ((diagOp p * E).trace).re = ∑ j, p j * (E j j).re := by
  unfold diagOp
  simp [Matrix.trace, Matrix.diagonal_mul, Complex.re_sum]

lemma diagOp_powerSum2 (p : Fin d → ℝ) : powerSum (diagOp p) 2 = ∑ j, p j ^ 2 := by
  unfold powerSum diagOp
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [Complex.re_sum, ← Complex.ofReal_pow]


variable (P : Protocol d)

/-- one-step kernel of the transcript recursion at a fixed state -/
def stepK (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  (P.step n (ρ,h)).map (fun y => (h.1, fun i => if i = n then Sum.inr y else h.2 i))

def updG (n : ℕ) (p : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    P.Seed × (ℕ → (Unit ⊕ P.Outcome)) :=
  (p.1.1, fun i => if i = n then Sum.inr p.2 else p.1.2 i)

lemma measurable_updG (n : ℕ) : Measurable (updG P n) := by
  unfold updG
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i = n
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

lemma measurable_stepK (n : ℕ) (ρ : State d) : Measurable (stepK P n ρ) := by
  have := P.step_markov n
  let κ : Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome :=
    (P.step n).comap (fun h => (ρ,h)) (measurable_const.prodMk measurable_id)
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have hG := measurable_updG P n
  have : (fun h => stepK P n ρ h s) = fun h => κ h (Prod.mk h ⁻¹' (updG P n ⁻¹' s)) := by
    funext h
    simp only [stepK, κ, Kernel.comap_apply]
    exact Measure.map_apply (hG.comp measurable_prodMk_left) hs
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hG hs)

instance isProb_stepK (n : ℕ) (ρ : State d) (h) : IsProbabilityMeasure (stepK P n ρ h) := by
  have := P.step_markov n
  unfold stepK
  exact Measure.isProbabilityMeasure_map (measurable_updG P n |>.comp measurable_prodMk_left).aemeasurable

lemma transcriptLaw_succ (ρ : State d) (n : ℕ) :
    transcriptLaw P ρ (n+1) = (transcriptLaw P ρ n).bind (stepK P n ρ) := rfl

def initLaw : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  P.seedLaw.map (fun r => (r, fun _ => Sum.inl ()))

instance : IsProbabilityMeasure (initLaw P) := by
  have := P.seed_probability
  unfold initLaw
  exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable

lemma isProb_bind {μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))} [IsProbabilityMeasure μ]
    (n : ℕ) (ρ : State d) : IsProbabilityMeasure (μ.bind (stepK P n ρ)) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_stepK P n ρ).aemeasurable]
  simp

/-- the coin-indexed law: at step j use state `σ` or `τ` according to `c j`. -/
def coinT (σ τ : State d) : (n : ℕ) → (Fin n → Bool) → Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))
  | 0, _ => initLaw P
  | n+1, c => (coinT σ τ n (Fin.init c)).bind (stepK P n (if c (Fin.last n) then τ else σ))

instance isProb_coinT (σ τ : State d) (n : ℕ) (c : Fin n → Bool) :
    IsProbabilityMeasure (coinT P σ τ n c) := by
  induction n with
  | zero => simp only [coinT]; infer_instance
  | succ n ih =>
    simp only [coinT]
    have := ih (Fin.init c)
    exact isProb_bind P n _

lemma bind_finset_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    (μ : ι → Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))))
    (K : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) → Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))))
    (hK : Measurable K) :
    (∑ i ∈ s, a i • μ i).bind K = ∑ i ∈ s, a i • (μ i).bind K := by
  ext A hA
  rw [Measure.bind_apply hA hK.aemeasurable]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lintegral_smul_measure, Measure.bind_apply hA hK.aemeasurable, smul_eq_mul]

lemma bind_add_kernel (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))))
    (K₁ K₂ : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) → Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))))
    (h₁ : Measurable K₁) (h₂ : Measurable K₂) (a b : ℝ≥0∞) :
    μ.bind (fun h => a • K₁ h + b • K₂ h) = a • μ.bind K₁ + b • μ.bind K₂ := by
  have hm : Measurable (fun h => a • K₁ h + b • K₂ h) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (((Measure.measurable_coe hs).comp h₁).const_mul a).add
      (((Measure.measurable_coe hs).comp h₂).const_mul b)
  ext A hA
  rw [Measure.bind_apply hA hm.aemeasurable]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.bind_apply hA h₁.aemeasurable, Measure.bind_apply hA h₂.aemeasurable]
  have m1 : Measurable (fun x => a * K₁ x A) := ((Measure.measurable_coe hA).comp h₁).const_mul a
  have n1 : Measurable fun x => K₁ x A := (Measure.measurable_coe hA).comp h₁
  have n2 : Measurable fun x => K₂ x A := (Measure.measurable_coe hA).comp h₂
  rw [lintegral_add_left m1, lintegral_const_mul a n1, lintegral_const_mul b n2]


/-- a diagonal probability vector packaged as a state -/
def stOf (p : Fin d → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) : State d :=
  ⟨diagOp p, diagOp_density p hp hs⟩

lemma born_mix {Ω : Type*} [MeasurableSpace Ω] (M : POVM d Ω) (p q : Fin d → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) (hq : ∀ j, 0 ≤ q j) (hqs : ∑ j, q j = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : ∀ j, 0 ≤ (1-t) * p j + t * q j) (hrs : ∑ j, ((1-t) * p j + t * q j) = 1) :
    M.born (stOf (fun j => (1-t) * p j + t * q j) hr hrs) =
      ENNReal.ofReal (1-t) • M.born (stOf p hp hps) + ENNReal.ofReal t • M.born (stOf q hq hqs) := by
  ext A hA
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [M.born_eq _ A hA, M.born_eq _ A hA, M.born_eq _ A hA]
  simp only [stOf]
  rw [diagOp_trace_mul_re, diagOp_trace_mul_re, diagOp_trace_mul_re]
  have hE : ∀ j, 0 ≤ (M.effect A j j).re := fun j =>
    (Complex.nonneg_iff.mp ((M.positive A hA).diag_nonneg (i := j))).1
  have h1 : 0 ≤ ∑ j, p j * (M.effect A j j).re :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hp j) (hE j))
  have h2 : 0 ≤ ∑ j, q j * (M.effect A j j).re :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hq j) (hE j))
  have : ∑ j, ((1-t) * p j + t * q j) * (M.effect A j j).re =
      (1-t) * ∑ j, p j * (M.effect A j j).re + t * ∑ j, q j * (M.effect A j j).re := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [this, ENNReal.ofReal_add (mul_nonneg (by linarith) h1) (mul_nonneg ht0 h2),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul ht0]

lemma stepK_mix (n : ℕ) (p q : Fin d → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) (hq : ∀ j, 0 ≤ q j) (hqs : ∑ j, q j = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : ∀ j, 0 ≤ (1-t) * p j + t * q j) (hrs : ∑ j, ((1-t) * p j + t * q j) = 1) :
    stepK P n (stOf (fun j => (1-t) * p j + t * q j) hr hrs) =
      fun h => ENNReal.ofReal (1-t) • stepK P n (stOf p hp hps) h +
        ENNReal.ofReal t • stepK P n (stOf q hq hqs) h := by
  funext h
  simp only [stepK]
  have hf : Measurable (fun y : P.Outcome => (h.1, fun i => if i = n then Sum.inr y else h.2 i)) :=
    (measurable_updG P n).comp measurable_prodMk_left
  rw [P.step_eq, P.step_eq, P.step_eq, born_mix _ p q hp hps hq hqs t ht0 ht1 hr hrs,
    Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul]

def gw (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t
def wt {n : ℕ} (t : ℝ) (c : Fin n → Bool) : ℝ := ∏ j, gw t (c j)

lemma gw_nonneg (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (b : Bool) : 0 ≤ gw t b := by
  cases b <;> simp [gw] <;> linarith

theorem transcript_decomp (p q : Fin d → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) (hq : ∀ j, 0 ≤ q j) (hqs : ∑ j, q j = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : ∀ j, 0 ≤ (1-t) * p j + t * q j) (hrs : ∑ j, ((1-t) * p j + t * q j) = 1) (n : ℕ) :
    transcriptLaw P (stOf (fun j => (1-t) * p j + t * q j) hr hrs) n =
      ∑ c : Fin n → Bool, ENNReal.ofReal (wt t c) •
        coinT P (stOf p hp hps) (stOf q hq hqs) n c := by
  induction n with
  | zero =>
    simp [wt, coinT, transcriptLaw, initLaw]
  | succ n ih =>
    rw [transcriptLaw_succ, ih, bind_finset_sum_smul P _ _ _ _ (measurable_stepK P n _),
      stepK_mix P n p q hp hps hq hqs t ht0 ht1 hr hrs]
    rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [bind_add_kernel P _ _ _ (measurable_stepK P n _) (measurable_stepK P n _)]
    have hs : ∀ b : Bool, (Fin.snocEquiv (fun _ => Bool)) (b, c) = Fin.snoc c b := fun b => rfl
    simp only [Fintype.sum_bool, hs, coinT, Fin.init_snoc, Fin.snoc_last,
      if_true, Bool.false_eq_true, if_false]
    have hw : ∀ b : Bool, wt t (Fin.snoc c b : Fin (n+1) → Bool) = wt t c * gw t b := by
      intro b
      simp [wt, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hw true, hw false]
    have hwn : 0 ≤ wt t c := Finset.prod_nonneg (fun j _ => gw_nonneg t ht0 ht1 _)
    rw [ENNReal.ofReal_mul hwn, ENNReal.ofReal_mul hwn, smul_add, smul_smul, smul_smul,
      mul_comm (ENNReal.ofReal (wt t c)) (ENNReal.ofReal (gw t true)),
      mul_comm (ENNReal.ofReal (wt t c)) (ENNReal.ofReal (gw t false))]
    simp only [gw, if_true, Bool.false_eq_true, if_false, mul_smul]
    rw [add_comm, smul_comm (ENNReal.ofReal (wt t c)) (ENNReal.ofReal t),
      smul_comm (ENNReal.ofReal (wt t c)) (ENNReal.ofReal (1 - t))]


lemma transcript_isProb (ρ : State d) (n : ℕ) : IsProbabilityMeasure (transcriptLaw P ρ n) := by
  induction n with
  | zero => show IsProbabilityMeasure (initLaw P); infer_instance
  | succ n ih => rw [transcriptLaw_succ]; exact isProb_bind P n ρ

lemma sum_wt (t : ℝ) (n : ℕ) : ∑ c : Fin n → Bool, wt t c = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => gw t b)]
  simp [gw]

lemma sum_wt_sq_div (t s : ℝ) (n : ℕ) :
    ∑ c : Fin n → Bool, wt t c ^ 2 / wt s c = (t^2 / s + (1-t)^2/(1-s)) ^ n := by
  unfold wt
  have : ∀ c : Fin n → Bool, (∏ j, gw t (c j)) ^ 2 / ∏ j, gw s (c j) =
      ∏ j, (gw t (c j) ^ 2 / gw s (c j)) := by
    intro c; rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => gw t b ^ 2 / gw s b)]
  simp [gw]

def pσ (d : ℕ) : Fin d → ℝ := fun _ => 1 / (d:ℝ)
def pτ {d : ℕ} (i0 : Fin d) : Fin d → ℝ := fun j => if j = i0 then 1 else 0

lemma pσ_nonneg : ∀ j, 0 ≤ pσ d j := fun j => by unfold pσ; positivity
lemma pσ_sum (hd : 0 < d) : ∑ j, pσ d j = 1 := by
  unfold pσ; simp; field_simp
lemma pτ_nonneg (i0 : Fin d) : ∀ j, 0 ≤ pτ i0 j := fun j => by unfold pτ; split_ifs <;> norm_num
lemma pτ_sum (i0 : Fin d) : ∑ j, pτ i0 j = 1 := by unfold pτ; simp

lemma mix_nonneg (i0 : Fin d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ j, 0 ≤ (1-t) * pσ d j + t * pτ i0 j := fun j =>
  add_nonneg (mul_nonneg (by linarith) (pσ_nonneg j)) (mul_nonneg ht0 (pτ_nonneg i0 j))

lemma mix_sum (hd : 0 < d) (i0 : Fin d) (t : ℝ) :
    ∑ j, ((1-t) * pσ d j + t * pτ i0 j) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pσ_sum hd, pτ_sum]; ring

lemma mix_purity (hd : 0 < d) (i0 : Fin d) (t : ℝ) :
    ∑ j, ((1-t) * pσ d j + t * pτ i0 j) ^ 2 = 1/(d:ℝ) + t^2 * (1 - 1/(d:ℝ)) := by
  have h : ∀ j, ((1-t) * pσ d j + t * pτ i0 j) ^ 2 =
      ((1-t)/(d:ℝ))^2 + (if j = i0 then (((1-t)/(d:ℝ) + t)^2 - ((1-t)/(d:ℝ))^2) else 0) := by
    intro j; unfold pσ pτ; split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  have : (d:ℝ) ≠ 0 := by positivity
  field_simp; ring


/-- the χ² / Cauchy–Schwarz step on finite weight vectors -/
lemma chi_sq_step {ι : Type*} [Fintype ι] (w0 w1 f : ι → ℝ) (hw1 : ∀ i, 0 < w1 i)
    (hs0 : ∑ i, w0 i = 1) (hs1 : ∑ i, w1 i = 1) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hgap : 1/3 ≤ ∑ i, (w0 i - w1 i) * f i) :
    13/9 ≤ ∑ i, w0 i ^ 2 / w1 i := by
  have e1 : ∑ i, (w0 i - w1 i) * f i = ∑ i, (w0 i - w1 i) * (f i - 1/2) := by
    have : ∑ i, (w0 i - w1 i) * (f i - 1/2) =
        ∑ i, (w0 i - w1 i) * f i - (1/2) * (∑ i, w0 i - ∑ i, w1 i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, hs0, hs1]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (w0 i - w1 i) / Real.sqrt (w1 i)) (fun i => Real.sqrt (w1 i) * (f i - 1/2))
  have e2 : ∀ i, (w0 i - w1 i) / Real.sqrt (w1 i) * (Real.sqrt (w1 i) * (f i - 1/2)) =
      (w0 i - w1 i) * (f i - 1/2) := by
    intro i
    have : Real.sqrt (w1 i) ≠ 0 := (Real.sqrt_pos.mpr (hw1 i)).ne'
    field_simp
  have e3 : ∀ i, ((w0 i - w1 i) / Real.sqrt (w1 i)) ^ 2 = w0 i ^ 2 / w1 i - 2 * w0 i + w1 i := by
    intro i
    rw [div_pow, Real.sq_sqrt (hw1 i).le]
    have := (hw1 i).ne'
    field_simp; ring
  have e4 : ∀ i, (Real.sqrt (w1 i) * (f i - 1/2)) ^ 2 ≤ w1 i / 4 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hw1 i).le]
    have : (f i - 1/2)^2 ≤ 1/4 := by nlinarith [hf0 i, hf1 i]
    nlinarith [hw1 i]
  simp_rw [e2, e3] at cs
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs0, hs1] at cs
  have h4 : ∑ i, (Real.sqrt (w1 i) * (f i - 1/2)) ^ 2 ≤ 1/4 := by
    calc _ ≤ ∑ i, w1 i / 4 := Finset.sum_le_sum (fun i _ => e4 i)
      _ = 1/4 := by rw [← Finset.sum_div, hs1]
  rw [← e1] at cs
  have hA : 0 ≤ ∑ i, w0 i ^ 2 / w1 i - 2 * 1 + 1 := by
    have : 0 ≤ ∑ i, ((w0 i - w1 i) / Real.sqrt (w1 i)) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    simp_rw [e3] at this
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs0, hs1] at this
    exact this
  have hB : (1/3:ℝ)^2 ≤ (∑ i, (w0 i - w1 i) * f i)^2 := by
    apply pow_le_pow_left₀ (by norm_num) hgap
  nlinarith

/-- `(1+χ)^N ≥ 13/9` forces `N χ ≥ 1/4`. -/
lemma pow_lower (χ : ℝ) (hχ : 0 ≤ χ) (N : ℕ) (h : 13/9 ≤ (1 + χ) ^ N) : 1/4 ≤ (N:ℝ) * χ := by
  by_contra hlt
  push Not at hlt
  have h1 : (1 + χ) ^ N ≤ Real.exp ((N:ℝ) * χ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp χ]) N
  have h2 : Real.exp ((N:ℝ) * χ) ≤ 1 / (1 - (N:ℝ) * χ) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have h3 : 1 / (1 - (N:ℝ) * χ) < 13/9 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  linarith


lemma measure_decomp_apply (p q : Fin d → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hps : ∑ j, p j = 1) (hq : ∀ j, 0 ≤ q j) (hqs : ∑ j, q j = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : ∀ j, 0 ≤ (1-t) * p j + t * q j) (hrs : ∑ j, ((1-t) * p j + t * q j) = 1) (n : ℕ)
    (A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) :
    (transcriptLaw P (stOf (fun j => (1-t) * p j + t * q j) hr hrs) n A).toReal =
      ∑ c : Fin n → Bool, wt t c * (coinT P (stOf p hp hps) (stOf q hq hqs) n c A).toReal := by
  rw [transcript_decomp P p q hp hps hq hqs t ht0 ht1 hr hrs n]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (show 0 ≤ wt t c from Finset.prod_nonneg (fun j _ => gw_nonneg t ht0 ht1 _))]
  · intro c _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end SpikeAux

open SpikeAux in
theorem solution : ∃ (c ε₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ (N : ℕ) (P : Protocol d), Succeeds P N ε → c * (Real.sqrt d / ε^2) ≤ (N : ℝ) := by
  refine ⟨1/512, 1/16, 16, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d hd ε hε hεle N P hS
  have hd0 : 0 < d := by omega
  have hdR : (16:ℝ) ≤ d := by exact_mod_cast hd
  set s := Real.sqrt d with hs_def
  have hs4 : 4 ≤ s := by
    rw [hs_def, show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hdR
  have hss : s ^ 2 = d := Real.sq_sqrt (by positivity)
  have hspos : 0 < s := by linarith
  let i0 : Fin d := ⟨0, hd0⟩
  set t0 : ℝ := 1 / s with ht0
  set t1 : ℝ := (1 + 8*ε) / s with ht1
  have ht0p : 0 < t0 := by positivity
  have ht01 : t0 ≤ t1 := by rw [ht0, ht1]; gcongr; linarith
  have ht1h : t1 ≤ 3/8 := by
    rw [ht1, div_le_iff₀ hspos]; nlinarith
  have ht0le : t0 ≤ 1 := by linarith
  have ht1le : t1 ≤ 1 := by linarith
  -- states
  have hr0 := mix_nonneg i0 t0 ht0p.le ht0le
  have hr1 := mix_nonneg i0 t1 (by linarith) ht1le
  have hrs0 := mix_sum hd0 i0 t0
  have hrs1 := mix_sum hd0 i0 t1
  set ρ0 := stOf (fun j => (1-t0) * pσ d j + t0 * pτ i0 j) hr0 hrs0
  set ρ1 := stOf (fun j => (1-t1) * pσ d j + t1 * pτ i0 j) hr1 hrs1
  have hP0 : powerSum ρ0.val 2 = 1/(d:ℝ) + t0^2 * (1 - 1/(d:ℝ)) := by
    simp only [ρ0, stOf]; rw [diagOp_powerSum2, mix_purity hd0]
  have hP1 : powerSum ρ1.val 2 = 1/(d:ℝ) + t1^2 * (1 - 1/(d:ℝ)) := by
    simp only [ρ1, stOf]; rw [diagOp_powerSum2, mix_purity hd0]
  set P0 := powerSum ρ0.val 2
  set P1 := powerSum ρ1.val 2
  -- separation
  have hsep : (1 + ε) * P0 < (1 - ε) * P1 := by
    rw [hP0, hP1, ht0, ht1, ← hss]
    have hu : 15/16 ≤ 1 - 1/s^2 := by
      have : 1/s^2 ≤ 1/16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hu1 : 1 - 1/s^2 ≤ 1 := by linarith [show (0:ℝ) ≤ 1/s^2 by positivity]
    set u := 1 - 1/s^2
    have e0 : 1/s^2 + (1/s)^2 * u = (1 + u) / s^2 := by field_simp
    have e1 : 1/s^2 + ((1 + 8*ε)/s)^2 * u = (1 + (1+8*ε)^2 * u) / s^2 := by field_simp
    rw [e0, e1, mul_div_assoc', mul_div_assoc']
    apply div_lt_div_of_pos_right _ (by positivity)
    have h3 : (15:ℝ) ≤ (1-ε)*(16+64*ε) := by nlinarith
    have h4 : (15:ℝ)*(15/16) ≤ (1-ε)*(16+64*ε)*u := by
      have := mul_le_mul h3 hu (by norm_num) (by nlinarith)
      linarith
    have hin : 0 < -2*(1+u) + (1-ε)*(16+64*ε)*u := by linarith
    have heq : (1-ε)*(1+(1+8*ε)^2*u) - (1+ε)*(1+u) = ε * (-2*(1+u) + (1-ε)*(16+64*ε)*u) := by ring
    nlinarith [mul_pos hε hin]
  -- events
  have hmo := P.measurable_output
  let E0 := {h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) | |P.output h - P0| ≤ ε * P0}
  let E1 := {h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) | |P.output h - P1| ≤ ε * P1}
  have hE0m : MeasurableSet E0 :=
    measurableSet_le ((hmo.sub measurable_const).abs) measurable_const
  have hE1m : MeasurableSet E1 :=
    measurableSet_le ((hmo.sub measurable_const).abs) measurable_const
  have hdisj : Disjoint E0 E1 := by
    rw [Set.disjoint_left]
    intro h h0 h1
    simp only [E0, E1, Set.mem_ofPred_eq, abs_le] at h0 h1
    linarith [h0.2, h1.1]
  have hS0 := hS ρ0
  have hS1 := hS ρ1
  -- T1(E0) ≤ 1/3
  have := transcript_isProb P ρ1 N
  have := transcript_isProb P ρ0 N
  have hT1 : (transcriptLaw P ρ1 N E0).toReal ≤ 1/3 := by
    have hu : transcriptLaw P ρ1 N E0 + transcriptLaw P ρ1 N E1 ≤ 1 := by
      rw [← measure_union hdisj hE1m]; exact prob_le_one
    have h23 : (2/3 : ℝ) ≤ (transcriptLaw P ρ1 N E1).toReal := by
      have := ENNReal.toReal_mono (measure_ne_top _ _) hS1
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    have hu' := ENNReal.toReal_mono ENNReal.one_ne_top hu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hu'
    simp at hu'
    linarith
  have hT0 : (2/3 : ℝ) ≤ (transcriptLaw P ρ0 N E0).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hS0
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  -- decomposition
  have hσ := pσ_nonneg (d := d)
  have hσs := pσ_sum hd0
  have hτ := pτ_nonneg i0
  have hτs := pτ_sum i0
  rw [measure_decomp_apply P _ _ hσ hσs hτ hτs t0 ht0p.le ht0le hr0 hrs0 N] at hT0
  rw [measure_decomp_apply P _ _ hσ hσs hτ hτs t1 (by linarith) ht1le hr1 hrs1 N] at hT1
  set f := fun c : Fin N → Bool => (coinT P (stOf _ hσ hσs) (stOf _ hτ hτs) N c E0).toReal
  have hf0 : ∀ c, 0 ≤ f c := fun c => ENNReal.toReal_nonneg
  have hf1 : ∀ c, f c ≤ 1 := by
    intro c
    haveI := isProb_coinT P (stOf _ hσ hσs) (stOf _ hτ hτs) N c
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one)
  have hw1 : ∀ c : Fin N → Bool, 0 < wt t1 c := by
    intro c; unfold wt
    refine Finset.prod_pos (fun j _ => ?_)
    unfold gw; split_ifs <;> linarith
  have hgap : 1/3 ≤ ∑ c, (wt t0 c - wt t1 c) * f c := by
    have : ∑ c, (wt t0 c - wt t1 c) * f c = ∑ c, wt t0 c * f c - ∑ c, wt t1 c * f c := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [this]; linarith
  have hchi := chi_sq_step (wt t0) (wt t1) f hw1 (sum_wt t0 N) (sum_wt t1 N) hf0 hf1 hgap
  rw [sum_wt_sq_div] at hchi
  set χ := (t1 - t0)^2 / (t1 * (1 - t1)) with hχ
  have hK : t0^2 / t1 + (1-t0)^2/(1-t1) = 1 + χ := by
    have : 0 < t1 := by linarith
    have : 0 < 1 - t1 := by linarith
    rw [hχ]; field_simp; ring
  rw [hK] at hchi
  have hχ0 : 0 ≤ χ := by
    rw [hχ]; apply div_nonneg (sq_nonneg _); apply mul_nonneg <;> linarith
  have hN := pow_lower χ hχ0 N hchi
  -- χ ≤ 128 ε² / s
  have hχle : χ ≤ 128 * ε^2 / s := by
    rw [hχ, div_le_div_iff₀ (by apply mul_pos <;> linarith) hspos]
    have e : t1 - t0 = 8 * ε / s := by rw [ht0, ht1]; ring
    rw [e]
    have h1 : 1/(2*s) ≤ t1 * (1 - t1) := by
      have : t0 * (1/2) ≤ t1 * (1 - t1) := by
        apply mul_le_mul ht01 (by linarith) (by norm_num) (by linarith)
      rw [ht0] at this; convert this using 1; field_simp
    have : (8 * ε / s)^2 * s = 128 * ε^2 * (1/(2*s)) := by field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hNχ : 1/4 ≤ (N:ℝ) * (128 * ε^2 / s) :=
    le_trans hN (mul_le_mul_of_nonneg_left hχle (Nat.cast_nonneg N))
  rw [← hs_def] at *
  have : 1/512 * (s / ε^2) = (1/4) * (s^2 / (128 * ε^2)) / s := by field_simp; ring
  rw [this, div_le_iff₀ hspos]
  have : (N:ℝ) * s = (N:ℝ) * (128 * ε^2 / s) * (s^2 / (128 * ε^2)) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hNχ (by positivity)
