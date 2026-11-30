-- Prove2me | solution 1 for IncoherentPurity.Adaptive.Supplement.nonadaptive_precision_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:11:50.497948+00:00
-- url     : https://prove2.me/submissions/923034be-450f-4a45-9e27-6206350b6e37

import Definitions.hex_d2.hex_27.Def_IncoherentPurity_Adaptive_Supplement_Testing
import Theorems.hex_f5.hex_a2.Thm_IncoherentPurity_Adaptive_Supplement_one_measurement_information
import Theorems.hex_45.hex_7b.Thm_IncoherentPurity_Adaptive_Supplement_nonadaptive_transcript_kl
import Theorems.hex_dc.hex_f9.Thm_BanditAlgorithm_pinsker_squared_event_difference

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive IncoherentPurity.Adaptive.Supplement

namespace NonadPrecAux

variable {d : ℕ}

/-! ### Haar existence -/

instance unitary_compact : CompactSpace (Unitary d) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hcl : IsClosed (Unitary d : Set (Op d)) := isClosed_unitary
  have hsub : (Unitary d : Set (Op d)) ⊆
      (Set.univ.pi (fun _ : Fin d => Set.univ.pi (fun _ : Fin d => Metric.closedBall (0:ℂ) 1)) :
        Set (Fin d → Fin d → ℂ)) := by
    intro U hU i _ j _
    simpa using entry_norm_bound_of_unitary hU i j
  exact (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) 1))
    ).of_isClosed_subset hcl hsub

def haarB (d : ℕ) : HaarBasis d where
  law := Measure.haarMeasure ⊤
  probability := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  invariant U := MeasureTheory.map_mul_left_eq_self _ U

/-! ### Transcript laws: probability and measurability in the state -/

variable (P : Protocol d)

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

def stepK (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  (P.step n (ρ,h)).map (fun y => (h.1, fun i => if i = n then Sum.inr y else h.2 i))

lemma stepK_apply (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)))
    (A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) (hA : MeasurableSet A) :
    stepK P n ρ h A = P.step n (ρ,h) (Prod.mk (ρ,h) ⁻¹'
      ((fun q : (State d × (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) × P.Outcome =>
        updG P n (q.1.2, q.2)) ⁻¹' A)) := by
  unfold stepK
  exact Measure.map_apply ((measurable_updG P n).comp measurable_prodMk_left) hA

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

lemma transcriptLaw_succ (ρ : State d) (n : ℕ) :
    transcriptLaw P ρ (n+1) = (transcriptLaw P ρ n).bind (stepK P n ρ) := rfl

lemma transcript_isProb (ρ : State d) (n : ℕ) : IsProbabilityMeasure (transcriptLaw P ρ n) := by
  induction n with
  | zero =>
    have := P.seed_probability
    exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | succ n ih =>
    rw [transcriptLaw_succ]
    have := P.step_markov n
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (measurable_stepK P n ρ).aemeasurable]
    have h1 : ∀ h, stepK P n ρ h Set.univ = 1 := by
      intro h
      rw [stepK_apply P n ρ h _ MeasurableSet.univ]
      simp
    simp [h1]

lemma measurable_transcriptLaw (n : ℕ) : Measurable (fun ρ : State d => transcriptLaw P ρ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have := P.step_markov n
    let κT : Kernel (State d) (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
      ⟨fun ρ => transcriptLaw P ρ n, ih⟩
    have : IsMarkovKernel κT := ⟨fun ρ => transcript_isProb P ρ n⟩
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp_rw [transcriptLaw_succ]
    have h1 : (fun ρ => ((transcriptLaw P ρ n).bind (stepK P n ρ)) A) =
        fun ρ => ∫⁻ h, stepK P n ρ h A ∂(κT ρ) := by
      funext ρ
      rw [Measure.bind_apply hA (measurable_stepK P n ρ).aemeasurable]
      rfl
    rw [h1]
    have hF : Measurable (fun p : State d × (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) =>
        stepK P n p.1 p.2 A) := by
      simp_rw [stepK_apply P n _ _ A hA]
      exact Kernel.measurable_kernel_prodMk_left
        (((measurable_updG P n).comp ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd)) hA)
    exact hF.lintegral_kernel_prod_right'

/-! ### Purity of the spiked state -/

lemma outer_mul_self (v : Direction d) : outer v.val * outer v.val = outer v.val := by
  have h := v.property
  simp only [Matrix.trace, Matrix.diag, outer] at h
  ext i j
  simp only [Matrix.mul_apply, outer]
  calc ∑ k, v.val i * star (v.val k) * (v.val k * star (v.val j))
      = v.val i * star (v.val j) * ∑ k, v.val k * star (v.val k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = v.val i * star (v.val j) := by rw [h, mul_one]

lemma powerSum_spike (hd : 0 < d) (θ : Set.Icc (0:ℝ) 1) (v : Direction d) :
    powerSum (spikeState hd θ v).val 2 = 1 / (d:ℝ) + (1 - 1/(d:ℝ)) * θ.val^2 := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hO := outer_mul_self v
  have hT : (outer v.val).trace = 1 := v.property
  show ((((1 - θ.val) / (d : ℝ)) • (1 : Op d) + θ.val • outer v.val) ^ 2).trace.re = _
  rw [pow_two]
  simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hO,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hT,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
  field_simp
  ring


/-! ### Arithmetic -/

lemma sep (D ε : ℝ) (hD : 16 ≤ D) (hε : 0 < ε) (hε' : ε ≤ 1/576) :
    (1+ε) * (1/D + (1-1/D)*(1/D)) < (1-ε) * (1/D + (1-1/D)*((1+8*ε)^2/D)) := by
  have hD0 : 0 < D := by linarith
  rw [← sub_pos]
  have key : (1-ε) * (1/D + (1-1/D)*((1+8*ε)^2/D)) - (1+ε) * (1/D + (1-1/D)*(1/D)) =
      ε * ((1 - 1/D) * (16 + 64*ε) - 2 - (1 - 1/D) - (1 - 1/D) * (1+8*ε)^2) / D := by
    field_simp; ring
  rw [key]
  apply div_pos _ hD0
  apply mul_pos hε
  have ha : 15/16 ≤ 1 - 1/D := by
    have : 1/D ≤ 1/16 := by rw [div_le_div_iff₀ hD0 (by norm_num)]; linarith
    linarith
  have ha1 : 1 - 1/D ≤ 1 := by have : 0 < 1/D := (by positivity); linarith
  have he : (1+8*ε)^2 ≤ 2 := by nlinarith
  nlinarith

lemma final_arith (u ε N : ℝ) (hu4 : 4 ≤ u) (hε : 0 < ε) (_hN : 0 ≤ N)
    (h : 2/9 ≤ N * (((1+8*ε)/u - 1/u)^2/(1 - 1/u))) : u^2/(576*ε^2) ≤ N := by
  have hu0 : 0 < u := by linarith
  have hc : ((1+8*ε)/u - 1/u)^2/(1 - 1/u) = 64*ε^2/(u*(u-1)) := by
    have : u - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hc] at h
  have hq : 0 < u*(u-1) := by nlinarith
  rw [mul_div_assoc', le_div_iff₀ hq] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end NonadPrecAux

open NonadPrecAux in
theorem solution : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1/576 ∧
  ∀ d : ℕ, 16 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ (N : ℕ) (P : Protocol d), IsNonadaptive P → Succeeds P N ε →
    (d : ℝ)/(576*ε^2) ≤ (N : ℝ) := by
  refine ⟨1/576, by norm_num, le_rfl, fun d hd ε hε hε0 N P hP hS => ?_⟩
  have hpos : 0 < d := by omega
  set H := haarB d
  set θ0 := testParameter hd ε hε hε0 false with hθ0def
  set θ1 := testParameter hd ε hε hε0 true with hθ1def
  have hD : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hu := Real.sq_sqrt (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have hu4 : 4 ≤ Real.sqrt d := by nlinarith [Real.sqrt_nonneg (d:ℝ)]
  have hθ0 : θ0.val = 1 / Real.sqrt d := by
    simp [θ0, testParameter, testStrength]
  have hθ1 : θ1.val = (1 + 8*ε) / Real.sqrt d := by
    simp [θ1, testParameter, testStrength]
  have hs : θ0.val < 1 := by
    rw [hθ0, div_lt_one (by linarith)]; linarith
  have ht : θ1.val < 1 := by
    rw [hθ1, div_lt_one (by linarith)]; linarith
  set μ := directionHaar hpos H
  have hmeasK : ∀ θ : Set.Icc (0:ℝ) 1,
      Measurable (fun v => transcriptLaw P (spikeState hpos θ v) N) := fun θ =>
    (measurable_transcriptLaw P N).comp (continuous_spikeState hpos θ).measurable
  have hprob : ∀ θ : Set.Icc (0:ℝ) 1,
      IsProbabilityMeasure (μ.bind (fun v => transcriptLaw P (spikeState hpos θ v) N)) := by
    intro θ
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (hmeasK θ).aemeasurable]
    have : ∀ v, transcriptLaw P (spikeState hpos θ v) N Set.univ = 1 := fun v => by
      have := transcript_isProb P (spikeState hpos θ v) N
      exact measure_univ
    simp [this]
  let pp : Set.Icc (0:ℝ) 1 → ℝ := fun θ => 1/(d:ℝ) + (1 - 1/(d:ℝ)) * θ.val^2
  let E : Set.Icc (0:ℝ) 1 → Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
    fun θ => {h | |P.output h - pp θ| ≤ ε * pp θ}
  have hEm : ∀ θ, MeasurableSet (E θ) := fun θ =>
    measurableSet_le ((P.measurable_output.sub_const _).abs) measurable_const
  have hTE : ∀ θ : Set.Icc (0:ℝ) 1, ENNReal.ofReal (2/3) ≤
      (μ.bind (fun v => transcriptLaw P (spikeState hpos θ v) N)) (E θ) := by
    intro θ
    rw [Measure.bind_apply (hEm θ) (hmeasK θ).aemeasurable]
    have h1 : ∀ v, ENNReal.ofReal (2/3) ≤ transcriptLaw P (spikeState hpos θ v) N (E θ) := by
      intro v
      have := hS (spikeState hpos θ v)
      rw [powerSum_spike] at this
      exact this
    calc ENNReal.ofReal (2/3) = ∫⁻ _v, ENNReal.ofReal (2/3) ∂μ := by simp
      _ ≤ _ := lintegral_mono h1
  have hdisj : Disjoint (E θ1) (E θ0) := by
    rw [Set.disjoint_left]
    intro h h1 h0
    simp only [E, Set.mem_ofPred_eq, abs_le] at h1 h0
    have := sep d ε hD hε hε0
    have e0 : pp θ0 = 1/(d:ℝ) + (1 - 1/(d:ℝ)) * (1/(d:ℝ)) := by
      simp only [pp, hθ0, div_pow, hu, one_pow]
    have e1 : pp θ1 = 1/(d:ℝ) + (1 - 1/(d:ℝ)) * ((1+8*ε)^2/(d:ℝ)) := by
      simp only [pp, hθ1, div_pow, hu]
    rw [e0] at h0; rw [e1] at h1
    nlinarith [h0.2, h1.1]
  set T1 := μ.bind (fun v => transcriptLaw P (spikeState hpos θ1 v) N)
  set T0 := μ.bind (fun v => transcriptLaw P (spikeState hpos θ0 v) N)
  have := hprob θ1
  have := hprob θ0
  set c := (θ1.val - θ0.val)^2 / (1 - θ0.val) with hcdef
  have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
  have hKL2 : InformationTheory.klDiv T1 T0 ≤ N * ENNReal.ofReal c :=
    nonadaptive_transcript_kl P hP μ (spikeState hpos θ0) (spikeState hpos θ1)
      (continuous_spikeState hpos θ0).measurable (continuous_spikeState hpos θ1).measurable N
      (ENNReal.ofReal c) (fun i r => by
        have h := one_measurement_information hpos H
          (P.measurement i (r, fun _ => Sum.inl ())) θ0 θ1 hs ht
        exact h.1.trans h.2)
  have hfin : InformationTheory.klDiv T1 T0 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hKL2
  have hpin := BanditAlgorithm.pinsker_squared_event_difference T1 T0 (hEm θ1) hfin
  have hP1 : 2/3 ≤ T1.real (E θ1) := by
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hTE θ1
  have hQ0 : 2/3 ≤ T0.real (E θ0) := by
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hTE θ0
  have hQ1 : T0.real (E θ1) ≤ 1/3 := by
    have h1 := measureReal_union (μ := T0) hdisj (hEm θ0)
    have h2 : T0.real (E θ1 ∪ E θ0) ≤ 1 := measureReal_le_one
    linarith
  have hKLr : (InformationTheory.klDiv T1 T0).toReal ≤ N * c := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hKL2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc0] at this
  have h29 : 2/9 ≤ (N:ℝ) * c := by nlinarith
  rw [hcdef, hθ0, hθ1] at h29
  have := final_arith (Real.sqrt d) ε N hu4 hε (Nat.cast_nonneg N) h29
  rwa [hu] at this
