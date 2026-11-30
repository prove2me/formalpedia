-- Prove2me | solution 1 for FoundationsRL.DECLower.constrainedDEC_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:28:28.128659+00:00
-- url     : https://prove2.me/submissions/9fe94614-bb70-4fee-89b5-29ec050e45c3

import Mathlib
import Definitions.hex_df.hex_e4.Def_FoundationsRL_DECLower_IsModel
import Definitions.hex_b5.hex_fd.Def_FoundationsRL_DECLower_constrainedDEC
import Definitions.hex_a4.hex_53.Def_FoundationsRL_DECLower_expRegret
import Definitions.hex_9b.hex_cd.Def_FoundationsRL_DECLower_avgActionDist
import Definitions.hex_89.hex_5a.Def_FoundationsRL_DECLower_hellingerSq

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

section Gen
variable {X : Type*} [MeasurableSpace X]

/-- restriction of a history of length `T` to its first `t` rounds -/
def res {T : ℕ} (t : ℕ) (ht : t ≤ T) (h : Fin T → X) : Fin t → X :=
  fun i => h (Fin.castLE ht i)

lemma measurable_res {T : ℕ} (t : ℕ) (ht : t ≤ T) : Measurable (res (X := X) t ht) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

/-- sequential law driven by kernels `κ t` from histories of length `t` to the next element -/
noncomputable def seqMeasure (κ : (t : ℕ) → Kernel (Fin t → X) X) : (t : ℕ) → Measure (Fin t → X)
  | 0 => Measure.dirac (isEmptyElim : Fin 0 → X)
  | t + 1 => ((seqMeasure κ t) ⊗ₘ (κ t)).map (fun x => Fin.snoc (α := fun _ => X) x.1 x.2)

end Gen

section Alg
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- one round of interaction: decision from the algorithm, then outcome from the kernel -/
noncomputable def algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O)) (t : ℕ) :
    Kernel (Fin t → D × ℝ × O) (D × ℝ × O) :=
  (alg.p t) ⊗ₖ (Kernel.prodMkLeft (Fin t → D × ℝ × O) K)

/-- expected value of `g` under the round-`t` policy at history `H` -/
noncomputable def polGap (alg : Algorithm D O) (g : D → ℝ) (t : ℕ) (H : Fin t → D × ℝ × O) : ℝ :=
  ∫ d, g d ∂(alg.p t H)

/-- cumulative expected `g` over the rounds of `H` -/
noncomputable def cumGap (alg : Algorithm D O) (g : D → ℝ) (t : ℕ) (H : Fin t → D × ℝ × O) : ℝ :=
  ∑ s : Fin t, polGap alg g s (res s s.isLt.le H)

/-- weight of the original policy in the stopped algorithm at round `t` -/
noncomputable def stopWeight (alg : Algorithm D O) (g : D → ℝ) (L : ℝ) (t : ℕ)
    (H : Fin t → D × ℝ × O) : ℝ :=
  if cumGap alg g t H + polGap alg g t H ≤ L then 1
  else max 0 ((L - cumGap alg g t H) / polGap alg g t H)

end Alg


section Stop
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma measurable_polGap (alg : Algorithm D O) {g : D → ℝ} (hg : Measurable g) (t : ℕ) :
    Measurable (polGap alg g t) :=
  (hg.stronglyMeasurable.integral_kernel (κ := alg.p t)).measurable

lemma measurable_cumGap (alg : Algorithm D O) {g : D → ℝ} (hg : Measurable g) (t : ℕ) :
    Measurable (cumGap alg g t) := by
  unfold cumGap
  exact Finset.measurable_sum _ (fun s _ => (measurable_polGap alg hg s).comp (measurable_res _ _))

lemma measurable_stopWeight (alg : Algorithm D O) {g : D → ℝ} (hg : Measurable g) (L : ℝ)
    (t : ℕ) : Measurable (stopWeight alg g L t) := by
  unfold stopWeight
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_le ((measurable_cumGap alg hg t).add (measurable_polGap alg hg t))
      measurable_const
  · exact measurable_const.max ((measurable_const.sub (measurable_cumGap alg hg t)).div
      (measurable_polGap alg hg t))

/-- the round-`t` kernel of the stopped algorithm: mixture of the original policy (weight
`stopWeight`) and the point mass at `π0` -/
noncomputable def stopKernel (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g) (L : ℝ)
    (π0 : D) (t : ℕ) : Kernel (Fin t → D × ℝ × O) D where
  toFun H := ENNReal.ofReal (stopWeight alg g L t H) • alg.p t H +
    ENNReal.ofReal (1 - stopWeight alg g L t H) • Measure.dirac π0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_stopWeight alg hg L t)).mul
      ((alg.p t).measurable_coe hs)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub
        (measurable_stopWeight alg hg L t))).mul measurable_const)

lemma stopWeight_mem (alg : Algorithm D O) {g : D → ℝ} (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (t : ℕ)
    (H : Fin t → D × ℝ × O) : 0 ≤ stopWeight alg g L t H ∧ stopWeight alg g L t H ≤ 1 := by
  have hG : 0 ≤ polGap alg g t H := integral_nonneg (fun d => hg0 d)
  unfold stopWeight
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    push Not at h
    rcases hG.eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact zero_le_one
    · rw [div_le_one h0]; linarith

/-- the stopped algorithm -/
noncomputable def stopAlg (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) : Algorithm D O where
  p t := stopKernel alg g hg L π0 t
  markov t := ⟨fun H => by
    constructor
    have h1 := stopWeight_mem alg hg0 L t H
    have := alg.markov t
    have : IsProbabilityMeasure (alg.p t H) := inferInstance
    change (ENNReal.ofReal (stopWeight alg g L t H) • alg.p t H +
      ENNReal.ofReal (1 - stopWeight alg g L t H) • Measure.dirac π0) Set.univ = 1
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1.1 (by linarith)]
    simp⟩

lemma stopAlg_p_apply (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) (t : ℕ) (H : Fin t → D × ℝ × O) :
    (stopAlg alg g hg hg0 L π0).p t H = ENNReal.ofReal (stopWeight alg g L t H) • alg.p t H +
      ENNReal.ofReal (1 - stopWeight alg g L t H) • Measure.dirac π0 := rfl

end Stop

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

section Gen
variable {X : Type*} [MeasurableSpace X]

lemma Hist.measurable_snoc (t : ℕ) :
    Measurable (fun x : (Fin t → X) × X => Fin.snoc (α := fun _ => X) x.1 x.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

lemma isFiniteMeasure_seqMeasure (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsFiniteKernel (κ t)] (t : ℕ) : IsFiniteMeasure (seqMeasure κ t) := by
  induction t with
  | zero => simp only [seqMeasure]; infer_instance
  | succ t ih => simp only [seqMeasure]; infer_instance

lemma isProbabilityMeasure_seqMeasure (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsMarkovKernel (κ t)] (t : ℕ) : IsProbabilityMeasure (seqMeasure κ t) := by
  induction t with
  | zero => simp only [seqMeasure]; infer_instance
  | succ t ih =>
    simp only [seqMeasure]
    exact Measure.isProbabilityMeasure_map (Hist.measurable_snoc t).aemeasurable

lemma lintegral_seqMeasure_succ (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsFiniteKernel (κ t)] (t : ℕ) {f : (Fin (t + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h ∂(seqMeasure κ (t + 1)) =
      ∫⁻ H, ∫⁻ x, f (Fin.snoc (α := fun _ => X) H x) ∂(κ t H) ∂(seqMeasure κ t) := by
  have := isFiniteMeasure_seqMeasure κ t
  rw [seqMeasure, lintegral_map hf (Hist.measurable_snoc t)]
  exact Measure.lintegral_compProd (f := fun a => f (Fin.snoc (α := fun _ => X) a.1 a.2))
    (hf.comp (Hist.measurable_snoc t))

omit [MeasurableSpace X] in
lemma Hist.res_snoc {t T : ℕ} (ht : t ≤ T) (H : Fin T → X) (x : X) :
    res t (ht.trans (Nat.le_succ T)) (Fin.snoc (α := fun _ => X) H x) = res t ht H := by
  funext i
  simp only [res]
  have : (Fin.castLE (ht.trans (Nat.le_succ T)) i : Fin (T + 1)) = Fin.castSucc (Fin.castLE ht i) :=
    Fin.ext rfl
  rw [this, Fin.snoc_castSucc]

omit [MeasurableSpace X] in
lemma Hist.res_self {T : ℕ} (h : Fin T → X) : res T le_rfl h = h := by
  funext i; simp [res]

lemma seqMeasure_map_res (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsMarkovKernel (κ t)] {t T : ℕ} (ht : t ≤ T) :
    (seqMeasure κ T).map (res t ht) = seqMeasure κ t := by
  induction T, ht using Nat.le_induction with
  | base =>
    have : res (X := X) t le_rfl = id := funext Hist.res_self
    rw [this, Measure.map_id]
  | succ T hT ih =>
    have := isProbabilityMeasure_seqMeasure κ T
    rw [seqMeasure, Measure.map_map (measurable_res _ _) (Hist.measurable_snoc T)]
    have hc : (res t (hT.trans (Nat.le_succ T))) ∘
        (fun x : (Fin T → X) × X => Fin.snoc (α := fun _ => X) x.1 x.2) =
        (res t hT) ∘ Prod.fst := by
      funext x; exact Hist.res_snoc hT x.1 x.2
    rw [hc, ← Measure.map_map (measurable_res _ _) measurable_fst, ← Measure.fst,
      Measure.fst_compProd, ih]

lemma lintegral_seqMeasure_res (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsMarkovKernel (κ t)] {t T : ℕ} (ht : t ≤ T) {f : (Fin t → X) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ h, f (res t ht h) ∂(seqMeasure κ T) = ∫⁻ H, f H ∂(seqMeasure κ t) := by
  rw [← lintegral_map hf (measurable_res t ht), seqMeasure_map_res κ ht]

end Gen

section Alg
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma histLaw_eq_seqMeasure (alg : Algorithm D O) (K : Kernel D (ℝ × O)) (t : ℕ) :
    histLaw alg K t = seqMeasure (algKernel alg K) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [histLaw, seqMeasure, ih]; rfl

instance isMarkovKernel_algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] (t : ℕ) : IsMarkovKernel (algKernel alg K t) := by
  have := alg.markov t
  unfold algKernel; infer_instance

instance isFiniteKernel_algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsFiniteKernel K] (t : ℕ) : IsFiniteKernel (algKernel alg K t) := by
  have := alg.markov t
  unfold algKernel; infer_instance

instance isProbabilityMeasure_histLaw (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] (t : ℕ) : IsProbabilityMeasure (histLaw alg K t) := by
  rw [histLaw_eq_seqMeasure]; exact isProbabilityMeasure_seqMeasure _ t

/-- lintegral against one round of interaction -/
lemma lintegral_algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsSFiniteKernel K]
    (t : ℕ) (H : Fin t → D × ℝ × O) {f : D × ℝ × O → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(algKernel alg K t H) = ∫⁻ d, ∫⁻ z, f (d, z) ∂(K d) ∂(alg.p t H) := by
  have := alg.markov t
  unfold algKernel
  rw [Kernel.lintegral_compProd _ _ _ hf]
  simp only [Kernel.prodMkLeft_apply]

lemma Hist.lintegral_histLaw_res (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    {t T : ℕ} (ht : t ≤ T) {f : (Fin t → D × ℝ × O) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f (res t ht h) ∂(histLaw alg K T) = ∫⁻ H, f H ∂(histLaw alg K t) := by
  rw [histLaw_eq_seqMeasure, histLaw_eq_seqMeasure]
  exact lintegral_seqMeasure_res _ ht hf

/-- the decision marginal of the full history law at round `t` -/
lemma histLaw_bind_policyAt (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) (t : Fin T) :
    (histLaw alg K T).bind (alg.policyAt T t) = (histLaw alg K t).bind (alg.p t) := by
  ext s hs
  rw [Measure.bind_apply hs (alg.policyAt T t).measurable.aemeasurable,
    Measure.bind_apply hs (alg.p t).measurable.aemeasurable]
  exact Hist.lintegral_histLaw_res alg K t.isLt.le ((alg.p t).measurable_coe hs)

lemma Hist.isProbabilityMeasure_bind (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] (t : ℕ) : IsProbabilityMeasure ((histLaw alg K t).bind (alg.p t)) := by
  have := alg.markov t
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (alg.p t).measurable.aemeasurable]
  simp

lemma isProbabilityMeasure_avgActionDist (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] {T : ℕ} (hT : 1 ≤ T) : IsProbabilityMeasure (avgActionDist alg K T) := by
  constructor
  unfold avgActionDist
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [histLaw_bind_policyAt]
  have : ∀ t : Fin T, ((histLaw alg K t).bind (alg.p t)) Set.univ = 1 := fun t =>
    (Hist.isProbabilityMeasure_bind alg K t).measure_univ
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (show T ≠ 0 by omega)) (ENNReal.natCast_ne_top T)

/-- integrals against the average action distribution -/
lemma lintegral_avgActionDist (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) {φ : D → ℝ≥0∞} (hφ : Measurable φ) :
    (T : ℝ≥0∞) * ∫⁻ d, φ d ∂(avgActionDist alg K T) =
      ∑ t : Fin T, ∫⁻ H, ∫⁻ d, φ d ∂(alg.p t H) ∂(histLaw alg K t) := by
  unfold avgActionDist
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [histLaw_bind_policyAt]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hT.ne')
    (ENNReal.natCast_ne_top T), one_mul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  exact Measure.lintegral_bind (alg.p t).measurable.aemeasurable hφ.aemeasurable

/-- the average action distribution is dominated by the sum of the round marginals -/
lemma avgActionDist_le (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) : avgActionDist alg K T ≤ ∑ t : Fin T, (histLaw alg K t).bind (alg.p t) := by
  unfold avgActionDist
  simp_rw [histLaw_bind_policyAt]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left bot_le ?_
  exact ENNReal.inv_le_one.2 (by exact_mod_cast hT)

/-- sums of per-round functionals along a full history -/
lemma lintegral_histLaw_sum_res (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) (φ : (t : ℕ) → (Fin t → D × ℝ × O) → ℝ≥0∞) (hφ : ∀ t, Measurable (φ t)) :
    ∫⁻ h, ∑ t : Fin T, φ t (res t t.isLt.le h) ∂(histLaw alg K T) =
      ∑ t : Fin T, ∫⁻ H, φ t H ∂(histLaw alg K t) := by
  rw [lintegral_finsetSum (μ := histLaw alg K T) Finset.univ
    (f := fun (t : Fin T) h => φ t (res t t.isLt.le h)) (fun t _ => (hφ t).comp (measurable_res _ _))]
  exact Finset.sum_congr rfl (fun t _ => Hist.lintegral_histLaw_res alg K t.isLt.le (hφ t))

lemma measurable_meanReward (K : Kernel D (ℝ × O)) : Measurable (meanReward K) :=
  (measurable_fst.stronglyMeasurable.integral_kernel (κ := K)).measurable

lemma Hist.ae_mem (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    ∀ᵐ z ∂(K d), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have := hK.1
  have hS : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set O)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have h0 : (K d) (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set O))ᶜ = 0 :=
    (prob_compl_eq_zero_iff hS).2 (hK.2 d)
  filter_upwards [mem_ae_iff.2 h0] with z hz
  exact hz.1

lemma Hist.integrable_fst (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    Integrable (fun z : ℝ × O => z.1) (K d) := by
  have := hK.1
  refine Integrable.mono' (integrable_const (1 : ℝ)) measurable_fst.aestronglyMeasurable ?_
  filter_upwards [Hist.ae_mem K hK d] with z hz
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hz.1, hz.2]

lemma meanReward_mem (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    0 ≤ meanReward K d ∧ meanReward K d ≤ 1 := by
  have := hK.1
  unfold meanReward
  constructor
  · exact integral_nonneg_of_ae (by filter_upwards [Hist.ae_mem K hK d] with z hz; exact hz.1)
  · calc ∫ z, z.1 ∂(K d) ≤ ∫ _z, (1 : ℝ) ∂(K d) :=
          integral_mono_ae (Hist.integrable_fst K hK d) (integrable_const 1)
            (by filter_upwards [Hist.ae_mem K hK d] with z hz; exact hz.2)
      _ = 1 := by simp

lemma Hist.bddAbove_meanReward (K : Kernel D (ℝ × O)) (hK : IsModel K) :
    BddAbove (Set.range (meanReward K)) :=
  ⟨1, by rintro _ ⟨d, rfl⟩; exact (meanReward_mem K hK d).2⟩

lemma optValue_mem [Nonempty D] (K : Kernel D (ℝ × O)) (hK : IsModel K) :
    0 ≤ optValue K ∧ optValue K ≤ 1 := by
  unfold optValue
  obtain ⟨d⟩ := ‹Nonempty D›
  exact ⟨le_ciSup_of_le (Hist.bddAbove_meanReward K hK) d (meanReward_mem K hK d).1,
    ciSup_le (fun d => (meanReward_mem K hK d).2)⟩

lemma meanReward_le_optValue (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    meanReward K d ≤ optValue K :=
  le_ciSup (Hist.bddAbove_meanReward K hK) d

lemma exists_meanReward_gt [Nonempty D] (K : Kernel D (ℝ × O)) (hK : IsModel K) {η : ℝ}
    (hη : 0 < η) : ∃ d, optValue K - η < meanReward K d :=
  exists_lt_of_lt_ciSup (by unfold optValue; linarith)

lemma isModel_of_mem_kernelHull (Ms : Set (Kernel D (ℝ × O))) (hMs : ∀ M ∈ Ms, IsModel M)
    {K : Kernel D (ℝ × O)} (hK : K ∈ kernelHull Ms) : IsModel K := by
  obtain ⟨n, w, Mi, hw0, hw1, hMi, hKd⟩ := hK
  have key : ∀ d (s : Set (ℝ × O)), (∀ i, Mi i d s = 1) → K d s = 1 := by
    intro d s hs
    rw [hKd d, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, hs, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]
  refine ⟨⟨fun d => ⟨key d _ (fun i => ?_)⟩⟩, fun d => key d _ (fun i => (hMs _ (hMi i)).2 d)⟩
  have := (hMs _ (hMi i)).1
  exact measure_univ

lemma Hist.gap_mem (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    0 ≤ gap K d ∧ gap K d ≤ 1 := by
  have : Nonempty D := ⟨d⟩
  unfold gap
  constructor
  · linarith [meanReward_le_optValue K hK d]
  · linarith [(optValue_mem K hK).2, (meanReward_mem K hK d).1]

lemma Hist.measurable_gap (K : Kernel D (ℝ × O)) : Measurable (gap K) :=
  measurable_const.sub (measurable_meanReward K)

/-- (6.37) in lintegral form -/
lemma expRegret_eq (alg : Algorithm D O) (K : Kernel D (ℝ × O)) (hK : IsModel K) (T : ℕ) :
    expRegret alg K T = (∑ t : Fin T, ∫⁻ H, ∫⁻ d, ENNReal.ofReal (gap K d) ∂(alg.p t H)
      ∂(histLaw alg K t)).toReal := by
  have := hK.1
  have hg := Hist.measurable_gap K
  have hint : ∀ (μ : Measure D) [IsProbabilityMeasure μ], ENNReal.ofReal (∫ d, gap K d ∂μ) =
      ∫⁻ d, ENNReal.ofReal (gap K d) ∂μ := by
    intro μ _
    refine ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall
      (fun d => (Hist.gap_mem K hK d).1))
    refine Integrable.mono' (integrable_const (1 : ℝ)) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun d => ?_))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Hist.gap_mem K hK d]
  unfold expRegret
  have hmeas : ∀ t : Fin T, Measurable (fun h => ∫ d, gap K d ∂(alg.policyAt T t h)) :=
    fun t => (hg.stronglyMeasurable.integral_kernel (κ := alg.policyAt T t)).measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun h =>
      Finset.sum_nonneg (fun t _ => integral_nonneg (fun d => (Hist.gap_mem K hK d).1))))
    (Finset.measurable_sum _ (fun t _ => hmeas t)).aestronglyMeasurable]
  congr 1
  have hpol : ∀ t : Fin T, IsMarkovKernel (alg.policyAt T t) := fun t => by
    have := alg.markov t; unfold Algorithm.policyAt; infer_instance
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun t _ =>
    integral_nonneg (fun d => (Hist.gap_mem K hK d).1))]
  have : ∀ h, ∀ t : Fin T, ENNReal.ofReal (∫ d, gap K d ∂(alg.policyAt T t h)) =
      ∫⁻ d, ENNReal.ofReal (gap K d) ∂(alg.p t (res t t.isLt.le h)) := by
    intro h t
    have := hpol t
    rw [hint]; rfl
  simp_rw [this]
  exact lintegral_histLaw_sum_res alg K T
    (fun t H => ∫⁻ d, ENNReal.ofReal (gap K d) ∂(alg.p t H))
    (fun t => (ENNReal.measurable_ofReal.comp hg).lintegral_kernel)

end Alg

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma polGap_nonneg (alg : Algorithm D O) {g : D → ℝ} (hg0 : ∀ d, 0 ≤ g d) (t : ℕ)
    (H : Fin t → D × ℝ × O) : 0 ≤ polGap alg g t H :=
  integral_nonneg (fun d => hg0 d)

/-- lintegrals against the stopped policy -/
lemma lintegral_stopAlg_p (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) (t : ℕ) (H : Fin t → D × ℝ × O)
    (φ : D → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ d, φ d ∂((stopAlg alg g hg hg0 L π0).p t H) =
      ENNReal.ofReal (stopWeight alg g L t H) * ∫⁻ d, φ d ∂(alg.p t H) +
        ENNReal.ofReal (1 - stopWeight alg g L t H) * φ π0 := by
  rw [stopAlg_p_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hφ]
  rfl

/-! ### Abstract sequence lemma -/

/-- abstract stop weight -/
noncomputable def absW (a : ℕ → ℝ) (L : ℝ) (t : ℕ) : ℝ :=
  if (∑ s ∈ Finset.range t, a s) + a t ≤ L then 1
  else max 0 ((L - ∑ s ∈ Finset.range t, a s) / a t)

lemma sum_absW_mul (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    ∑ t ∈ Finset.range n, absW a L t * a t = min (∑ s ∈ Finset.range n, a s) L := by
  induction n with
  | zero => simp [hL]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    set c := ∑ s ∈ Finset.range n, a s
    unfold absW
    split_ifs with h1
    · have : c ≤ L := by linarith [ha n]
      rw [min_eq_left this, min_eq_left h1, one_mul]
    · push Not at h1
      rcases lt_or_ge c L with h2 | h2
      · have hpos : 0 < a n := by linarith
        rw [min_eq_left h2.le, min_eq_right h1.le, max_eq_right (div_nonneg (by linarith) hpos.le),
          div_mul_cancel₀ _ hpos.ne']
        ring
      · rw [min_eq_right h2, min_eq_right h1.le]
        have : (L - c) / a n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (ha n)
        rw [max_eq_left this, zero_mul, add_zero]

lemma absW_eq_one_of_le (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) {L : ℝ} {n t : ℕ} (htn : t < n)
    (h : ∑ s ∈ Finset.range n, a s ≤ L) : absW a L t = 1 := by
  unfold absW
  rw [if_pos]
  rw [← Finset.sum_range_succ]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 htn)
    (fun i _ _ => ha i)) h

/-! ### Connecting to histories -/

/-- per-round gaps along a full history -/
noncomputable def histA (alg : Algorithm D O) (g : D → ℝ) {T : ℕ} (h : Fin T → D × ℝ × O)
    (t : ℕ) : ℝ :=
  if ht : t < T then polGap alg g t (res t ht.le h) else 0

lemma histA_nonneg (alg : Algorithm D O) {g : D → ℝ} (hg0 : ∀ d, 0 ≤ g d) {T : ℕ}
    (h : Fin T → D × ℝ × O) (t : ℕ) : 0 ≤ histA alg g h t := by
  unfold histA; split_ifs
  · exact polGap_nonneg alg hg0 _ _
  · exact le_rfl

lemma cumGap_res (alg : Algorithm D O) (g : D → ℝ) {T : ℕ} (h : Fin T → D × ℝ × O) (t : ℕ)
    (ht : t ≤ T) : cumGap alg g t (res t ht h) = ∑ s ∈ Finset.range t, histA alg g h s := by
  unfold cumGap
  rw [Finset.sum_range (fun s => histA alg g h s)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  unfold histA
  rw [dif_pos (lt_of_lt_of_le s.isLt ht)]
  rfl

lemma stopWeight_res (alg : Algorithm D O) (g : D → ℝ) (L : ℝ) {T : ℕ}
    (h : Fin T → D × ℝ × O) (t : ℕ) (ht : t < T) :
    stopWeight alg g L t (res t ht.le h) = absW (histA alg g h) L t := by
  unfold stopWeight absW
  rw [cumGap_res alg g h t ht.le]
  have : polGap alg g t (res t ht.le h) = histA alg g h t := by
    unfold histA; rw [dif_pos ht]
  rw [this]

lemma sum_fin_eq_range {T : ℕ} (f : ℕ → ℝ) : ∑ t : Fin T, f t = ∑ t ∈ Finset.range T, f t :=
  Finset.sum_range f |>.symm

/-- the stopped cumulative gap: either the algorithm is never stopped, or the weighted
cumulative gap reaches exactly `L` -/
lemma stopWeight_dichotomy (alg : Algorithm D O) {g : D → ℝ} (hg0 : ∀ d, 0 ≤ g d)
    {L : ℝ} (hL : 0 ≤ L) {T : ℕ} (h : Fin T → D × ℝ × O) :
    (∀ t : Fin T, stopWeight alg g L t (res t t.isLt.le h) = 1) ∨
      ∑ t : Fin T, stopWeight alg g L t (res t t.isLt.le h) *
        polGap alg g t (res t t.isLt.le h) = L := by
  have hsum : ∑ t : Fin T, stopWeight alg g L t (res t t.isLt.le h) *
      polGap alg g t (res t t.isLt.le h) =
      ∑ t ∈ Finset.range T, absW (histA alg g h) L t * histA alg g h t := by
    rw [Finset.sum_range (fun t => absW (histA alg g h) L t * histA alg g h t)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [stopWeight_res alg g L h t t.isLt]
    congr 1
    unfold histA; rw [dif_pos t.isLt]
  by_cases hc : ∑ s ∈ Finset.range T, histA alg g h s ≤ L
  · left
    intro t
    rw [stopWeight_res alg g L h t t.isLt]
    exact absW_eq_one_of_le _ (histA_nonneg alg hg0 h) t.isLt hc
  · right
    rw [hsum, sum_absW_mul _ (histA_nonneg alg hg0 h) hL, min_eq_right (not_le.1 hc).le]

lemma sum_stopWeight_mul_le (alg : Algorithm D O) {g : D → ℝ} (hg0 : ∀ d, 0 ≤ g d)
    {L : ℝ} (hL : 0 ≤ L) {T : ℕ} (h : Fin T → D × ℝ × O) :
    ∑ t : Fin T, stopWeight alg g L t (res t t.isLt.le h) *
        polGap alg g t (res t t.isLt.le h) ≤ L := by
  have hsum : ∑ t : Fin T, stopWeight alg g L t (res t t.isLt.le h) *
      polGap alg g t (res t t.isLt.le h) =
      ∑ t ∈ Finset.range T, absW (histA alg g h) L t * histA alg g h t := by
    rw [Finset.sum_range (fun t => absW (histA alg g h) L t * histA alg g h t)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [stopWeight_res alg g L h t t.isLt]
    congr 1
    unfold histA; rw [dif_pos t.isLt]
  rw [hsum, sum_absW_mul _ (histA_nonneg alg hg0 h) hL]
  exact min_le_right _ _

/-! ### Agreement before stopping -/

/-- "never stopped before round `t`" -/
def unstopped (alg : Algorithm D O) (g : D → ℝ) (L : ℝ) (t : ℕ) : Set (Fin t → D × ℝ × O) :=
  {H | ∀ s : Fin t, stopWeight alg g L s (res s s.isLt.le H) = 1}

lemma measurableSet_unstopped (alg : Algorithm D O) {g : D → ℝ} (hg : Measurable g) (L : ℝ)
    (t : ℕ) : MeasurableSet (unstopped alg g L t) := by
  have : unstopped alg g L t = ⋂ s : Fin t,
      (fun H => stopWeight alg g L s (res s s.isLt.le H)) ⁻¹' {1} := by
    ext H; simp [unstopped]
  rw [this]
  exact MeasurableSet.iInter (fun s =>
    ((measurable_stopWeight alg hg L s).comp (measurable_res _ _)) (measurableSet_singleton 1))

lemma res_snoc {t : ℕ} (H : Fin t → D × ℝ × O) (x : D × ℝ × O) (s : ℕ) (hs : s ≤ t + 1)
    (hs' : s ≤ t) : res s hs (Fin.snoc (α := fun _ => D × ℝ × O) H x) = res s hs' H := by
  funext i
  unfold res
  have : (Fin.castLE hs i : Fin (t + 1)) = Fin.castSucc (Fin.castLE hs' i) := Fin.ext rfl
  rw [this, Fin.snoc_castSucc]

lemma res_self {t : ℕ} (H : Fin t → D × ℝ × O) (ht : t ≤ t) : res t ht H = H := by
  funext i; rfl

lemma res_snoc_self {t : ℕ} (H : Fin t → D × ℝ × O) (x : D × ℝ × O) (ht : t ≤ t + 1) :
    res t ht (Fin.snoc (α := fun _ => D × ℝ × O) H x) = H := by
  rw [res_snoc H x t ht le_rfl, res_self]

lemma mem_unstopped_snoc (alg : Algorithm D O) (g : D → ℝ) (L : ℝ) {t : ℕ}
    (H : Fin t → D × ℝ × O) (x : D × ℝ × O) :
    Fin.snoc (α := fun _ => D × ℝ × O) H x ∈ unstopped alg g L (t + 1) ↔
      H ∈ unstopped alg g L t ∧ stopWeight alg g L t H = 1 := by
  simp only [unstopped, Set.mem_ofPred_eq]
  rw [Fin.forall_fin_succ']
  apply and_congr
  · apply forall_congr'
    intro s
    have h1 := res_snoc H x (s.castSucc : ℕ) (Fin.castSucc s).isLt.le s.isLt.le
    rw [h1]
    exact Iff.rfl
  · have h1 := res_snoc_self H x (Fin.last t).isLt.le
    change stopWeight alg g L t (res t (Fin.last t).isLt.le
      (Fin.snoc (α := fun _ => D × ℝ × O) H x)) = 1 ↔ _
    rw [h1]

lemma stopWeight_pos_mem (alg : Algorithm D O) {g : D → ℝ} (hg0 : ∀ d, 0 ≤ g d) (L : ℝ)
    {t : ℕ} (H : Fin t → D × ℝ × O) (hw : stopWeight alg g L t H ≠ 0) :
    H ∈ unstopped alg g L t := by
  intro s
  -- view H as a history of length t
  have hcum : cumGap alg g t H ≤ L := by
    by_contra hc
    push Not at hc
    apply hw
    unfold stopWeight
    rw [if_neg (by linarith [polGap_nonneg alg hg0 t H])]
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (polGap_nonneg alg hg0 t H))
  rw [← res_self H le_rfl] at hcum
  rw [cumGap_res alg g H t le_rfl] at hcum
  have := stopWeight_res alg g L H s s.isLt
  rw [this]
  exact absW_eq_one_of_le _ (histA_nonneg alg hg0 H) s.isLt hcum

lemma stopAlg_p_eq_of_one (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) {t : ℕ} (H : Fin t → D × ℝ × O)
    (hw : stopWeight alg g L t H = 1) :
    (stopAlg alg g hg hg0 L π0).p t H = alg.p t H := by
  rw [stopAlg_p_apply, hw]
  simp

lemma lintegral_indicator_unstopped (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) (K : Kernel D (ℝ × O)) [IsMarkovKernel K] (t : ℕ) :
    ∀ {ψ : (Fin t → D × ℝ × O) → ℝ≥0∞}, Measurable ψ →
    ∫⁻ H, (unstopped alg g L t).indicator ψ H ∂(histLaw alg K t) =
      ∫⁻ H, (unstopped alg g L t).indicator ψ H
        ∂(histLaw (stopAlg alg g hg hg0 L π0) K t) := by
  induction t with
  | zero => intro ψ _; rfl
  | succ t ih =>
    intro ψ hψ
    set alg' := stopAlg alg g hg hg0 L π0
    have hmeasI : Measurable ((unstopped alg g L (t + 1)).indicator ψ) :=
      hψ.indicator (measurableSet_unstopped alg hg L (t + 1))
    rw [histLaw_eq_seqMeasure, histLaw_eq_seqMeasure,
      lintegral_seqMeasure_succ _ t hmeasI, lintegral_seqMeasure_succ _ t hmeasI]
    -- inner function
    set G : (Fin t → D × ℝ × O) → ℝ≥0∞ := fun H =>
      if stopWeight alg g L t H = 1 then
        ∫⁻ x, ψ (Fin.snoc (α := fun _ => D × ℝ × O) H x) ∂(algKernel alg K t H) else 0 with hG
    have hmeasF : Measurable (fun H : Fin t → D × ℝ × O =>
        ∫⁻ x, ψ (Fin.snoc (α := fun _ => D × ℝ × O) H x) ∂(algKernel alg K t H)) := by
      have : Measurable (fun p : (Fin t → D × ℝ × O) × (D × ℝ × O) =>
          ψ (Fin.snoc (α := fun _ => D × ℝ × O) p.1 p.2)) :=
        hψ.comp (measurable_pi_lambda _ (fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]; exact measurable_snd
          · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst))
      exact this.lintegral_kernel_prod_right'
    have hGm : Measurable G := by
      refine Measurable.ite ?_ hmeasF measurable_const
      exact (measurable_stopWeight alg hg L t) (measurableSet_singleton 1)
    have key : ∀ (alg'' : Algorithm D O), (∀ H, stopWeight alg g L t H = 1 →
        alg''.p t H = alg.p t H) →
        ∀ H, ∫⁻ x, (unstopped alg g L (t + 1)).indicator ψ
          (Fin.snoc (α := fun _ => D × ℝ × O) H x) ∂(algKernel alg'' K t H) =
          (unstopped alg g L t).indicator G H := by
      intro alg'' hp H
      have := alg''.markov t
      have := alg.markov t
      by_cases hU : H ∈ unstopped alg g L t
      · rw [Set.indicator_of_mem hU]
        by_cases hw : stopWeight alg g L t H = 1
        · simp only [hG, if_pos hw]
          have hk : algKernel alg'' K t H = algKernel alg K t H := by
            unfold algKernel
            ext s hs
            rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs, hp H hw]
          rw [hk]
          refine lintegral_congr (fun x => ?_)
          rw [Set.indicator_of_mem ((mem_unstopped_snoc alg g L H x).2 ⟨hU, hw⟩)]
        · simp only [hG, if_neg hw]
          refine (lintegral_congr (fun x => ?_)).trans lintegral_zero
          rw [Set.indicator_of_notMem (fun hm => hw ((mem_unstopped_snoc alg g L H x).1 hm).2)]
      · rw [Set.indicator_of_notMem hU]
        refine (lintegral_congr (fun x => ?_)).trans lintegral_zero
        rw [Set.indicator_of_notMem (fun hm => hU ((mem_unstopped_snoc alg g L H x).1 hm).1)]
    have e1 := key alg (fun _ _ => rfl)
    have e2 := key alg' (fun H hw => stopAlg_p_eq_of_one alg g hg hg0 L π0 H hw)
    simp_rw [e1, e2]
    rw [← histLaw_eq_seqMeasure, ← histLaw_eq_seqMeasure]
    exact ih hGm

/-- before stopping, the stopped and the original algorithm induce the same history law:
functionals carrying the factor `stopWeight` have the same expectation -/
lemma lintegral_stopWeight_mul_histLaw (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) (K : Kernel D (ℝ × O)) [IsMarkovKernel K] (t : ℕ)
    {φ : (Fin t → D × ℝ × O) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ H, ENNReal.ofReal (stopWeight alg g L t H) * φ H ∂(histLaw alg K t) =
      ∫⁻ H, ENNReal.ofReal (stopWeight alg g L t H) * φ H
        ∂(histLaw (stopAlg alg g hg hg0 L π0) K t) := by
  have hψ : Measurable (fun H => ENNReal.ofReal (stopWeight alg g L t H) * φ H) :=
    (ENNReal.measurable_ofReal.comp (measurable_stopWeight alg hg L t)).mul hφ
  have heq : (fun H => ENNReal.ofReal (stopWeight alg g L t H) * φ H) =
      (unstopped alg g L t).indicator
        (fun H => ENNReal.ofReal (stopWeight alg g L t H) * φ H) := by
    funext H
    by_cases hw : stopWeight alg g L t H = 0
    · classical
      rw [Set.indicator_apply]; split_ifs <;> simp [hw]
    · rw [Set.indicator_of_mem (stopWeight_pos_mem alg hg0 L H hw)]
  rw [heq]
  exact lintegral_indicator_unstopped alg g hg hg0 L π0 K t hψ

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace KA

variable {X : Type*} [MeasurableSpace X]

lemma measurable_init (t : ℕ) : Measurable (fun H : Fin (t + 1) → X => Fin.init H) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

lemma measurable_last (t : ℕ) : Measurable (fun H : Fin (t + 1) → X => H (Fin.last t)) :=
  measurable_pi_apply _

/-- generic recursive product of factors -/
noncomputable def prodR (f : (t : ℕ) → (Fin t → X) → X → ℝ) : (t : ℕ) → (Fin t → X) → ℝ
  | 0, _ => 1
  | t + 1, H => prodR f t (Fin.init H) * f t (Fin.init H) (H (Fin.last t))

lemma prodR_zero (f : (t : ℕ) → (Fin t → X) → X → ℝ) (H : Fin 0 → X) : prodR f 0 H = 1 := rfl

lemma prodR_succ (f : (t : ℕ) → (Fin t → X) → X → ℝ) (t : ℕ) (H : Fin (t + 1) → X) :
    prodR f (t + 1) H = prodR f t (Fin.init H) * f t (Fin.init H) (H (Fin.last t)) := rfl

lemma prodR_snoc (f : (t : ℕ) → (Fin t → X) → X → ℝ) (t : ℕ) (H : Fin t → X) (x : X) :
    prodR f (t + 1) (Fin.snoc (α := fun _ => X) H x) = prodR f t H * f t H x := by
  rw [prodR_succ, Fin.init_snoc, Fin.snoc_last]

lemma measurable_prodR (f : (t : ℕ) → (Fin t → X) → X → ℝ)
    (hf : ∀ t, Measurable (fun p : (Fin t → X) × X => f t p.1 p.2)) :
    ∀ t, Measurable (prodR f t)
  | 0 => measurable_const
  | t + 1 => by
    have h1 : Measurable (fun H : Fin (t + 1) → X => prodR f t (Fin.init H)) :=
      (measurable_prodR f hf t).comp (measurable_init t)
    have h2 : Measurable (fun H : Fin (t + 1) → X => f t (Fin.init H) (H (Fin.last t))) :=
      (hf t).comp ((measurable_init t).prodMk (measurable_last t))
    exact h1.mul h2

lemma prodR_nonneg (f : (t : ℕ) → (Fin t → X) → X → ℝ) (hf : ∀ t H x, 0 ≤ f t H x) :
    ∀ t H, 0 ≤ prodR f t H
  | 0, _ => zero_le_one
  | t + 1, H => mul_nonneg (prodR_nonneg f hf t _) (hf _ _ _)

lemma prodR_le_one (f : (t : ℕ) → (Fin t → X) → X → ℝ) (hf : ∀ t H x, 0 ≤ f t H x)
    (hf1 : ∀ t H x, f t H x ≤ 1) : ∀ t H, prodR f t H ≤ 1
  | 0, _ => le_rfl
  | t + 1, H => mul_le_one₀ (prodR_le_one f hf hf1 t _) (hf _ _ _) (hf1 _ _ _)

lemma prodR_const_eq (g : X → ℝ) : ∀ t (H : Fin t → X),
    prodR (fun _ _ x => g x) t H = ∏ i, g (H i)
  | 0, H => by simp [prodR_zero]
  | t + 1, H => by
    rw [prodR_succ, prodR_const_eq g t, Fin.prod_univ_castSucc]
    rfl


section Step
variable (κ : (t : ℕ) → Kernel (Fin t → X) X) [∀ t, IsFiniteKernel (κ t)]

lemma lintegral_step (f : (t : ℕ) → (Fin t → X) → X → ℝ)
    (hf : ∀ t, Measurable (fun p : (Fin t → X) × X => f t p.1 p.2)) (hf0 : ∀ t H x, 0 ≤ f t H x)
    (t : ℕ) {F : (Fin t → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (Fin.init h) * ENNReal.ofReal (prodR f (t + 1) h) ∂(seqMeasure κ (t + 1)) =
      ∫⁻ H, F H * ENNReal.ofReal (prodR f t H) * ∫⁻ x, ENNReal.ofReal (f t H x) ∂(κ t H)
        ∂(seqMeasure κ t) := by
  rw [lintegral_seqMeasure_succ κ t]
  · refine lintegral_congr (fun H => ?_)
    simp_rw [Fin.init_snoc, prodR_snoc]
    rw [← lintegral_const_mul]
    · refine lintegral_congr (fun x => ?_)
      rw [ENNReal.ofReal_mul (prodR_nonneg f hf0 t H), mul_assoc]
    · exact ENNReal.measurable_ofReal.comp ((hf t).comp measurable_prodMk_left)
  · exact (hF.comp (measurable_init t)).mul
      (ENNReal.measurable_ofReal.comp (measurable_prodR f hf (t + 1)))

/-- consistency of a density whose one-step factor integrates to one -/
lemma lintegral_step_one (f : (t : ℕ) → (Fin t → X) → X → ℝ)
    (hf : ∀ t, Measurable (fun p : (Fin t → X) × X => f t p.1 p.2)) (hf0 : ∀ t H x, 0 ≤ f t H x)
    (t : ℕ) (h1 : ∀ᵐ H ∂(seqMeasure κ t), ∫⁻ x, ENNReal.ofReal (f t H x) ∂(κ t H) = 1)
    {F : (Fin t → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (Fin.init h) * ENNReal.ofReal (prodR f (t + 1) h) ∂(seqMeasure κ (t + 1)) =
      ∫⁻ H, F H * ENNReal.ofReal (prodR f t H) ∂(seqMeasure κ t) := by
  rw [lintegral_step κ f hf hf0 t hF]
  refine lintegral_congr_ae (h1.mono fun H hH => ?_)
  dsimp only; rw [hH, mul_one]

end Step

section Spec
variable (κ : (t : ℕ) → Kernel (Fin t → X) X) (r : X → ℝ)

/-- per-round Hellinger-type defect `1 - ∫ √(r(1-r)) dκ_t(H)` -/
noncomputable def dft (t : ℕ) (H : Fin t → X) : ℝ≥0∞ :=
  1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(κ t H)

noncomputable def hR (t : ℕ) (H : Fin t → X) : ℝ := (dft κ r t H).toReal

noncomputable def cumR : (t : ℕ) → (Fin t → X) → ℝ
  | 0, _ => 0
  | t + 1, H => cumR t (Fin.init H) + hR κ r t (Fin.init H)

def active (t : ℕ) (H : Fin t → X) : Prop := cumR κ r t H + hR κ r t H ≤ 1 / 2

open Classical in
noncomputable def fS (t : ℕ) (H : Fin t → X) (x : X) : ℝ :=
  if active κ r t H then r x else 1 - r x

open Classical in
noncomputable def fG (t : ℕ) (H : Fin t → X) (x : X) : ℝ :=
  if active κ r t H then Real.sqrt (r x * (1 - r x)) else 1 - r x

open Classical in
noncomputable def hT (t : ℕ) (H : Fin t → X) : ℝ≥0∞ :=
  if active κ r t H then dft κ r t H else 0

noncomputable def cumS : (t : ℕ) → (Fin t → X) → ℝ≥0∞
  | 0, _ => 0
  | t + 1, H => cumS t (Fin.init H) + hT κ r t (Fin.init H)

lemma dft_le_one (t : ℕ) (H : Fin t → X) : dft κ r t H ≤ 1 := tsub_le_self

lemma dft_ne_top (t : ℕ) (H : Fin t → X) : dft κ r t H ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (dft_le_one κ r t H)

lemma ofReal_hR (t : ℕ) (H : Fin t → X) : ENNReal.ofReal (hR κ r t H) = dft κ r t H :=
  ENNReal.ofReal_toReal (dft_ne_top κ r t H)

lemma hR_nonneg (t : ℕ) (H : Fin t → X) : 0 ≤ hR κ r t H := ENNReal.toReal_nonneg

lemma cumR_nonneg : ∀ (t : ℕ) (H : Fin t → X), 0 ≤ cumR κ r t H
  | 0, _ => le_rfl
  | t + 1, H => add_nonneg (cumR_nonneg t _) (hR_nonneg κ r t _)

lemma cumR_succ (t : ℕ) (H : Fin (t + 1) → X) :
    cumR κ r (t + 1) H = cumR κ r t (Fin.init H) + hR κ r t (Fin.init H) := rfl

lemma cumS_succ (t : ℕ) (H : Fin (t + 1) → X) :
    cumS κ r (t + 1) H = cumS κ r t (Fin.init H) + hT κ r t (Fin.init H) := rfl

variable {r}

lemma measurable_dft (hr : Measurable r) (t : ℕ) : Measurable (dft κ r t) := by
  unfold dft
  refine measurable_const.sub (Measurable.lintegral_kernel ?_)
  exact ENNReal.measurable_ofReal.comp ((hr.mul (measurable_const.sub hr)).sqrt)

lemma measurable_hR (hr : Measurable r) (t : ℕ) : Measurable (hR κ r t) :=
  ENNReal.measurable_toReal.comp (measurable_dft κ hr t)

lemma measurable_cumR (hr : Measurable r) : ∀ t, Measurable (cumR κ r t)
  | 0 => measurable_const
  | t + 1 => ((measurable_cumR hr t).comp (measurable_init t)).add
      ((measurable_hR κ hr t).comp (measurable_init t))

lemma measurableSet_active (hr : Measurable r) (t : ℕ) :
    MeasurableSet {H : Fin t → X | active κ r t H} :=
  measurableSet_le ((measurable_cumR κ hr t).add (measurable_hR κ hr t)) measurable_const

lemma measurable_hT (hr : Measurable r) (t : ℕ) : Measurable (hT κ r t) := by
  unfold hT
  exact Measurable.ite (measurableSet_active κ hr t) (measurable_dft κ hr t) measurable_const

lemma measurable_cumS (hr : Measurable r) : ∀ t, Measurable (cumS κ r t)
  | 0 => measurable_const
  | t + 1 => ((measurable_cumS hr t).comp (measurable_init t)).add
      ((measurable_hT κ hr t).comp (measurable_init t))

lemma measurable_fS (hr : Measurable r) (t : ℕ) :
    Measurable (fun p : (Fin t → X) × X => fS κ r t p.1 p.2) := by
  unfold fS
  exact Measurable.ite ((measurableSet_active κ hr t).preimage measurable_fst)
    (hr.comp measurable_snd) ((measurable_const.sub hr).comp measurable_snd)

lemma measurable_fG (hr : Measurable r) (t : ℕ) :
    Measurable (fun p : (Fin t → X) × X => fG κ r t p.1 p.2) := by
  unfold fG
  exact Measurable.ite ((measurableSet_active κ hr t).preimage measurable_fst)
    (((hr.mul (measurable_const.sub hr)).sqrt).comp measurable_snd)
    ((measurable_const.sub hr).comp measurable_snd)

lemma fS_nonneg (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (t : ℕ) (H : Fin t → X) (x : X) :
    0 ≤ fS κ r t H x := by
  unfold fS; split_ifs
  · exact hr0 x
  · linarith [hr1 x]

lemma fG_nonneg (hr1 : ∀ x, r x ≤ 1) (t : ℕ) (H : Fin t → X) (x : X) :
    0 ≤ fG κ r t H x := by
  unfold fG; split_ifs
  · exact Real.sqrt_nonneg _
  · linarith [hr1 x]

lemma fG_eq_sqrt (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (t : ℕ) (H : Fin t → X) (x : X) :
    fG κ r t H x = Real.sqrt (fS κ r t H x * (1 - r x)) := by
  unfold fG fS; split_ifs
  · rfl
  · rw [Real.sqrt_mul_self (by linarith [hr1 x])]

lemma prodR_fG_eq (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) : ∀ (t : ℕ) (H : Fin t → X),
    prodR (fG κ r) t H =
      Real.sqrt (prodR (fS κ r) t H * prodR (fun _ _ x => 1 - r x) t H)
  | 0, H => by simp [prodR_zero]
  | t + 1, H => by
    rw [prodR_succ, prodR_succ, prodR_succ, prodR_fG_eq hr0 hr1 t, fG_eq_sqrt κ hr0 hr1,
      ← Real.sqrt_mul (mul_nonneg (prodR_nonneg _ (fS_nonneg κ hr0 hr1) t _)
        (prodR_nonneg _ (fun _ _ x => by linarith [hr1 x]) t _))]
    congr 1; ring

lemma cumR_le_succ (t : ℕ) (H : Fin (t + 1) → X) : cumR κ r t (Fin.init H) ≤ cumR κ r (t + 1) H := by
  rw [cumR_succ]; linarith [hR_nonneg κ r t (Fin.init H)]

/-- while the cumulative defect stays below `1/2`, the stopped density is the `r`-density -/
lemma prodR_fS_eq_of_cumR_le : ∀ (t : ℕ) (H : Fin t → X), cumR κ r t H ≤ 1 / 2 →
    prodR (fS κ r) t H = prodR (fun _ _ x => r x) t H
  | 0, H, _ => rfl
  | t + 1, H, hc => by
    have hact : active κ r t (Fin.init H) := by
      unfold active; rw [← cumR_succ]; exact hc
    rw [prodR_succ, prodR_succ, prodR_fS_eq_of_cumR_le t _ ((cumR_le_succ κ t H).trans hc)]
    unfold fS; rw [if_pos hact]

lemma cumS_le : ∀ (t : ℕ) (H : Fin t → X), cumS κ r t H ≤ ENNReal.ofReal (min (cumR κ r t H) (1 / 2))
  | 0, H => by simp [cumS]
  | t + 1, H => by
    rw [cumS_succ]
    have ih := cumS_le t (Fin.init H)
    have hnn := cumR_nonneg κ r t (Fin.init H)
    have hh := hR_nonneg κ r t (Fin.init H)
    unfold hT
    split_ifs with hact
    · unfold active at hact
      rw [← ofReal_hR κ r t (Fin.init H), cumR_succ, min_eq_left hact]
      calc cumS κ r t (Fin.init H) + ENNReal.ofReal (hR κ r t (Fin.init H))
          ≤ ENNReal.ofReal (cumR κ r t (Fin.init H)) + ENNReal.ofReal (hR κ r t (Fin.init H)) := by
            gcongr; exact ih.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        _ = _ := (ENNReal.ofReal_add hnn hh).symm
    · rw [add_zero]
      refine ih.trans (ENNReal.ofReal_le_ofReal ?_)
      exact min_le_min (cumR_le_succ κ t H) le_rfl

lemma cumS_le_half (t : ℕ) (H : Fin t → X) : cumS κ r t H ≤ ENNReal.ofReal (1 / 2) :=
  (cumS_le κ t H).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))

end Spec

section Round
variable (κ : (t : ℕ) → Kernel (Fin t → X) X) {r : X → ℝ}

lemma sqrt_mul_one_sub_le (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (x : X) :
    2 * Real.sqrt (r x * (1 - r x)) ≤ 1 := by
  have h0 : 0 ≤ r x * (1 - r x) := mul_nonneg (hr0 x) (by linarith [hr1 x])
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg (r x * (1 - r x))
  nlinarith [sq_nonneg (r x - 1 / 2), sq_nonneg (2 * Real.sqrt (r x * (1 - r x)) - 1)]

lemma rho_le_one (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (t : ℕ)
    (H : Fin t → X)
    (hH : ∫⁻ x, ENNReal.ofReal (r x) ∂(κ t H) = 1 ∧ ∫⁻ x, ENNReal.ofReal (1 - r x) ∂(κ t H) = 1) :
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(κ t H) ≤ 1 := by
  have h2 : 2 * ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(κ t H) ≤ 2 * 1 := by
    have hm : Measurable (fun x => ENNReal.ofReal (Real.sqrt (r x * (1 - r x)))) :=
      ENNReal.measurable_ofReal.comp ((hr.mul (measurable_const.sub hr)).sqrt)
    rw [← lintegral_const_mul _ hm]
    calc ∫⁻ x, 2 * ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(κ t H)
        ≤ ∫⁻ x, (ENNReal.ofReal (r x) + ENNReal.ofReal (1 - r x)) ∂(κ t H) := by
          refine lintegral_mono (fun x => ?_)
          rw [← ENNReal.ofReal_add (hr0 x) (by linarith [hr1 x])]
          have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [this, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith [sqrt_mul_one_sub_le hr0 hr1 x])
      _ = 2 * 1 := by
          rw [lintegral_add_left (f := fun x => ENNReal.ofReal (r x)) (ENNReal.measurable_ofReal.comp hr),
            hH.1, hH.2]; norm_num
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

lemma lintegral_fS (t : ℕ) (H : Fin t → X)
    (hH : ∫⁻ x, ENNReal.ofReal (r x) ∂(κ t H) = 1 ∧ ∫⁻ x, ENNReal.ofReal (1 - r x) ∂(κ t H) = 1) :
    ∫⁻ x, ENNReal.ofReal (fS κ r t H x) ∂(κ t H) = 1 := by
  unfold fS; split_ifs
  · exact hH.1
  · exact hH.2

lemma lintegral_fG_add (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (t : ℕ)
    (H : Fin t → X)
    (hH : ∫⁻ x, ENNReal.ofReal (r x) ∂(κ t H) = 1 ∧ ∫⁻ x, ENNReal.ofReal (1 - r x) ∂(κ t H) = 1) :
    ∫⁻ x, ENNReal.ofReal (fG κ r t H x) ∂(κ t H) + hT κ r t H = 1 := by
  unfold fG hT; split_ifs
  · unfold dft
    exact add_tsub_cancel_of_le (rho_le_one κ hr hr0 hr1 t H hH)
  · rw [add_zero]; exact hH.2

end Round

section Induct
variable (κ : (t : ℕ) → Kernel (Fin t → X) X) [∀ t, IsFiniteKernel (κ t)]

lemma seqMeasure_zero : seqMeasure κ 0 = Measure.dirac (isEmptyElim : Fin 0 → X) := rfl

lemma lintegral_seqMeasure_zero {f : (Fin 0 → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ H, f H ∂(seqMeasure κ 0) = f isEmptyElim := by
  rw [seqMeasure_zero, lintegral_dirac' _ hf]

/-- total mass of a density with normalized factors -/
lemma lintegral_prodR_eq_one (f : (t : ℕ) → (Fin t → X) → X → ℝ)
    (hf : ∀ t, Measurable (fun p : (Fin t → X) × X => f t p.1 p.2)) (hf0 : ∀ t H x, 0 ≤ f t H x)
    (T : ℕ) (h1 : ∀ t < T, ∀ᵐ H ∂(seqMeasure κ t), ∫⁻ x, ENNReal.ofReal (f t H x) ∂(κ t H) = 1) :
    ∀ t ≤ T, ∫⁻ H, ENNReal.ofReal (prodR f t H) ∂(seqMeasure κ t) = 1
  | 0, _ => by
    rw [lintegral_seqMeasure_zero κ (f := fun H => ENNReal.ofReal (prodR f 0 H))
      (ENNReal.measurable_ofReal.comp (measurable_prodR f hf 0))]
    simp [prodR_zero]
  | t + 1, ht => by
    have := lintegral_step_one κ f hf hf0 t (h1 t (by omega)) (F := fun _ => 1) measurable_const
    simp only [one_mul] at this
    rw [this]
    exact lintegral_prodR_eq_one f hf hf0 T h1 t (by omega)

/-- expectation of a cumulative sum of per-round functionals -/
lemma lintegral_cum (f : (t : ℕ) → (Fin t → X) → X → ℝ)
    (hf : ∀ t, Measurable (fun p : (Fin t → X) × X => f t p.1 p.2)) (hf0 : ∀ t H x, 0 ≤ f t H x)
    (T : ℕ) (h1 : ∀ t < T, ∀ᵐ H ∂(seqMeasure κ t), ∫⁻ x, ENNReal.ofReal (f t H x) ∂(κ t H) = 1)
    (c φ : (t : ℕ) → (Fin t → X) → ℝ≥0∞) (hc : ∀ t, Measurable (c t)) (hφ : ∀ t, Measurable (φ t))
    (hc0 : ∀ H, c 0 H = 0)
    (hcs : ∀ t (H : Fin (t + 1) → X), c (t + 1) H = c t (Fin.init H) + φ t (Fin.init H)) :
    ∀ t ≤ T, ∫⁻ H, c t H * ENNReal.ofReal (prodR f t H) ∂(seqMeasure κ t) =
      ∑ u ∈ Finset.range t, ∫⁻ H, φ u H * ENNReal.ofReal (prodR f u H) ∂(seqMeasure κ u)
  | 0, _ => by simp [hc0]
  | t + 1, ht => by
    have hstep := lintegral_step_one κ f hf hf0 t (h1 t (by omega))
      (F := fun H => c t H + φ t H) ((hc t).add (hφ t))
    simp_rw [hcs, hstep, add_mul]
    rw [lintegral_add_left (f := fun H => c t H * ENNReal.ofReal (prodR f t H))
      ((hc t).mul (ENNReal.measurable_ofReal.comp (measurable_prodR f hf t))),
      Finset.sum_range_succ, lintegral_cum f hf hf0 T h1 c φ hc hφ hc0 hcs t (by omega)]

end Induct

section RealIneq

lemma two_sqrt_mul_le {S B c : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hc : 0 < c) :
    2 * Real.sqrt (S * B) ≤ c * S + B / c := by
  have h1 : 4 * (S * B) ≤ (c * S + B / c) ^ 2 := by
    have : (c * S + B / c) ^ 2 - 4 * (S * B) = (c * S - B / c) ^ 2 := by
      field_simp; try ring
    nlinarith [sq_nonneg (c * S - B / c)]
  have h2 : 0 ≤ c * S + B / c := by positivity
  calc 2 * Real.sqrt (S * B) = Real.sqrt (4 * (S * B)) := by
        rw [Real.sqrt_mul' 4 (mul_nonneg hS hB), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt ((c * S + B / c) ^ 2) := Real.sqrt_le_sqrt h1
    _ = c * S + B / c := Real.sqrt_sq h2

lemma abs_sq_sub_add_le {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c) :
    |u ^ 2 - v ^ 2| + c * (u * v) ≤ (c / 2 + 1 / c) * (u ^ 2 + v ^ 2) := by
  have key : 2 * c * (|u ^ 2 - v ^ 2| + c * (u * v)) ≤ 2 * c * ((c / 2 + 1 / c) * (u ^ 2 + v ^ 2)) := by
    have e : 2 * c * ((c / 2 + 1 / c) * (u ^ 2 + v ^ 2)) = c ^ 2 * (u ^ 2 + v ^ 2) + 2 * (u ^ 2 + v ^ 2) := by
      field_simp; try ring
    rw [e]
    rcases le_total u v with h | h
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith [sq_nonneg (c * (v - u) - (u + v)), sq_nonneg (u - v)]
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (c * (u - v) - (u + v)), sq_nonneg (u - v)]
  exact le_of_mul_le_mul_left key (by positivity)

lemma abs_sub_add_le {S B c : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hc : 0 < c) :
    |S - B| + c * Real.sqrt (S * B) ≤ (c / 2 + 1 / c) * (S + B) := by
  have h := abs_sq_sub_add_le (Real.sqrt_nonneg S) (Real.sqrt_nonneg B) hc
  rwa [Real.sq_sqrt hS, Real.sq_sqrt hB, ← Real.sqrt_mul hS] at h

/-- final real arithmetic -/
lemma final_arith {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (h : ∀ c c' : ℝ, 0 < c → 0 < c' → W ≤ c * ((c' / 2 + δ / c') / 2) + 2 / c) :
    2 * W ≤ 5 * δ ^ ((1 : ℝ) / 4) := by
  rcases hδ.eq_or_lt with h0 | hpos
  · subst h0
    have hW0 : W ≤ 0 := by
      by_contra hneg
      push Not at hneg
      have := h (9 / (2 * W)) ((9 / (2 * W)) ^ (-2 : ℤ)) (by positivity) (by positivity)
      have e : 9 / (2 * W) * (((9 / (2 * W)) ^ (-2 : ℤ) / 2 + 0 / (9 / (2 * W)) ^ (-2 : ℤ)) / 2) +
          2 / (9 / (2 * W)) = W / 2 := by
        simp only [zpow_neg, zpow_ofNat, zero_div, add_zero]
        field_simp; try ring
      linarith
    have : (0 : ℝ) ^ ((1 : ℝ) / 4) = 0 := Real.zero_rpow (by norm_num)
    rw [this]; linarith
  · set q := δ ^ ((1 : ℝ) / 4) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hpos _
    have hq4 : q ^ 4 = δ := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
    have := h (5 / (3 * q)) (7 * q ^ 2 / 5) (by positivity) (by positivity)
    have e : 5 / (3 * q) * ((7 * q ^ 2 / 5 / 2 + δ / (7 * q ^ 2 / 5)) / 2) + 2 / (5 / (3 * q)) =
        333 / 140 * q := by
      rw [← hq4]; field_simp; try ring
    linarith

end RealIneq

section Main
variable (κ : (t : ℕ) → Kernel (Fin t → X) X) [∀ t, IsFiniteKernel (κ t)] {r : X → ℝ}
  (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) {T : ℕ}
  (hκ : ∀ t < T, ∀ᵐ H ∂(seqMeasure κ t),
      ∫⁻ x, ENNReal.ofReal (r x) ∂(κ t H) = 1 ∧ ∫⁻ x, ENNReal.ofReal (1 - r x) ∂(κ t H) = 1)

/-- factor families -/
def fA (r : X → ℝ) : (t : ℕ) → (Fin t → X) → X → ℝ := fun _ _ x => r x
def fB (r : X → ℝ) : (t : ℕ) → (Fin t → X) → X → ℝ := fun _ _ x => 1 - r x

include hr in
lemma measurable_fA (t : ℕ) : Measurable (fun p : (Fin t → X) × X => fA r t p.1 p.2) :=
  hr.comp measurable_snd
include hr in
lemma measurable_fB (t : ℕ) : Measurable (fun p : (Fin t → X) × X => fB r t p.1 p.2) :=
  (measurable_const.sub hr).comp measurable_snd
include hr0 in
lemma fA_nonneg (t : ℕ) (H : Fin t → X) (x : X) : 0 ≤ fA r t H x := hr0 x
include hr1 in
lemma fB_nonneg (t : ℕ) (H : Fin t → X) (x : X) : 0 ≤ fB r t H x := by
  unfold fB; linarith [hr1 x]

lemma mofr {f : (t : ℕ) → (Fin t → X) → X → ℝ}
    (hf : ∀ t, Measurable (fun p : (Fin t → X) × X => f t p.1 p.2)) (t : ℕ) :
    Measurable (fun H => ENNReal.ofReal (prodR f t H)) :=
  ENNReal.measurable_ofReal.comp (measurable_prodR f hf t)

include hκ in
lemma h1A : ∀ t < T, ∀ᵐ H ∂(seqMeasure κ t), ∫⁻ x, ENNReal.ofReal (fA r t H x) ∂(κ t H) = 1 :=
  fun t ht => (hκ t ht).mono fun _ hH => hH.1
include hκ in
lemma h1B : ∀ t < T, ∀ᵐ H ∂(seqMeasure κ t), ∫⁻ x, ENNReal.ofReal (fB r t H x) ∂(κ t H) = 1 :=
  fun t ht => (hκ t ht).mono fun _ hH => hH.2
include hκ in
lemma h1S : ∀ t < T, ∀ᵐ H ∂(seqMeasure κ t), ∫⁻ x, ENNReal.ofReal (fS κ r t H x) ∂(κ t H) = 1 :=
  fun t ht => (hκ t ht).mono fun H hH => lintegral_fS κ t H hH

include hr hr0 hr1 hκ in
lemma telescope : ∀ t ≤ T, ∫⁻ H, ENNReal.ofReal (prodR (fG κ r) t H) ∂(seqMeasure κ t) +
    ∑ u ∈ Finset.range t, ∫⁻ H, hT κ r u H * ENNReal.ofReal (prodR (fG κ r) u H) ∂(seqMeasure κ u)
      = 1
  | 0, _ => by
    rw [lintegral_seqMeasure_zero κ (f := fun H => ENNReal.ofReal (prodR (fG κ r) 0 H))
      (mofr (measurable_fG κ hr) 0)]
    simp [prodR_zero]
  | t + 1, ht => by
    have hstep := lintegral_step κ (fG κ r) (measurable_fG κ hr) (fG_nonneg κ hr1) t
      (F := fun _ => 1) measurable_const
    simp only [one_mul] at hstep
    have hcomb : ∫⁻ H, ENNReal.ofReal (prodR (fG κ r) t H) *
          ∫⁻ x, ENNReal.ofReal (fG κ r t H x) ∂(κ t H) ∂(seqMeasure κ t) +
        ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fG κ r) t H) ∂(seqMeasure κ t) =
        ∫⁻ H, ENNReal.ofReal (prodR (fG κ r) t H) ∂(seqMeasure κ t) := by
      have hm : Measurable (fun H => hT κ r t H * ENNReal.ofReal (prodR (fG κ r) t H)) :=
        (measurable_hT κ hr t).mul (mofr (measurable_fG κ hr) t)
      rw [← lintegral_add_right _ hm]
      refine lintegral_congr_ae ((hκ t (by omega)).mono fun H hH => ?_)
      dsimp only
      rw [mul_comm (hT κ r t H), ← mul_add, lintegral_fG_add κ hr hr0 hr1 t H hH, mul_one]
    rw [Finset.sum_range_succ, hstep]
    calc _ = (∫⁻ H, ENNReal.ofReal (prodR (fG κ r) t H) *
          ∫⁻ x, ENNReal.ofReal (fG κ r t H x) ∂(κ t H) ∂(seqMeasure κ t) +
        ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fG κ r) t H) ∂(seqMeasure κ t)) +
        ∑ u ∈ Finset.range t, ∫⁻ H, hT κ r u H * ENNReal.ofReal (prodR (fG κ r) u H)
          ∂(seqMeasure κ u) := by ring
      _ = 1 := by rw [hcomb]; exact telescope t (by omega)

include hr hr0 hr1 hκ in
lemma mass_S : ∫⁻ H, ENNReal.ofReal (prodR (fS κ r) T H) ∂(seqMeasure κ T) = 1 :=
  lintegral_prodR_eq_one κ (fS κ r) (measurable_fS κ hr) (fS_nonneg κ hr0 hr1) T (h1S κ hκ) T le_rfl
include hr hr0 hκ in
lemma mass_A : ∫⁻ H, ENNReal.ofReal (prodR (fA r) T H) ∂(seqMeasure κ T) = 1 :=
  lintegral_prodR_eq_one κ (fA r) (measurable_fA hr) (fA_nonneg hr0) T (h1A κ hκ) T le_rfl
include hr hr1 hκ in
lemma mass_B : ∫⁻ H, ENNReal.ofReal (prodR (fB r) T H) ∂(seqMeasure κ T) = 1 :=
  lintegral_prodR_eq_one κ (fB r) (measurable_fB hr) (fB_nonneg hr1) T (h1B κ hκ) T le_rfl

include hr hr0 hr1 hκ in
lemma sum_hT_S_le : ∑ t ∈ Finset.range T,
    ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H) ∂(seqMeasure κ t) ≤ ENNReal.ofReal (1 / 2) := by
  rw [← lintegral_cum κ (fS κ r) (measurable_fS κ hr) (fS_nonneg κ hr0 hr1) T (h1S κ hκ)
    (cumS κ r) (hT κ r) (measurable_cumS κ hr) (measurable_hT κ hr) (fun _ => rfl)
    (fun _ _ => rfl) T le_rfl]
  calc ∫⁻ H, cumS κ r T H * ENNReal.ofReal (prodR (fS κ r) T H) ∂(seqMeasure κ T)
      ≤ ∫⁻ H, ENNReal.ofReal (1 / 2) * ENNReal.ofReal (prodR (fS κ r) T H) ∂(seqMeasure κ T) :=
        lintegral_mono (fun H => by gcongr; exact cumS_le_half κ T H)
    _ = ENNReal.ofReal (1 / 2) := by
        rw [lintegral_const_mul _ (mofr (measurable_fS κ hr) T), mass_S κ hr hr0 hr1 hκ, mul_one]

include hr hr1 hκ in
lemma lintegral_cumR_B : ∫⁻ H, ENNReal.ofReal (cumR κ r T H) * ENNReal.ofReal (prodR (fB r) T H)
    ∂(seqMeasure κ T) = ∑ t ∈ Finset.range T,
      ∫⁻ H, dft κ r t H * ENNReal.ofReal (prodR (fB r) t H) ∂(seqMeasure κ t) := by
  refine lintegral_cum κ (fB r) (measurable_fB hr) (fB_nonneg hr1) T (h1B κ hκ)
    (fun t H => ENNReal.ofReal (cumR κ r t H)) (dft κ r)
    (fun t => ENNReal.measurable_ofReal.comp (measurable_cumR κ hr t)) (measurable_dft κ hr)
    (fun _ => by simp [cumR]) (fun t H => ?_) T le_rfl
  rw [cumR_succ, ENNReal.ofReal_add (cumR_nonneg κ r t _) (hR_nonneg κ r t _), ofReal_hR]

lemma sum_dft_B_eq (T : ℕ) : ∑ t ∈ Finset.range T,
      ∫⁻ H, dft κ r t H * ENNReal.ofReal (prodR (fB r) t H) ∂(seqMeasure κ t) =
    ∑ t ∈ Finset.range T, ∫⁻ H, ENNReal.ofReal (∏ i, (1 - r (H i))) *
        (1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(κ t H)) ∂(seqMeasure κ t) := by
  refine Finset.sum_congr rfl (fun t _ => lintegral_congr (fun H => ?_))
  rw [mul_comm]
  have : prodR (fB r) t H = ∏ i, (1 - r (H i)) := prodR_const_eq (fun x => 1 - r x) t H
  rw [this]; rfl

lemma hT_le_dft (t : ℕ) (H : Fin t → X) : hT κ r t H ≤ dft κ r t H := by
  unfold hT; split_ifs
  · exact le_rfl
  · exact bot_le

include hr hr0 hr1 in
lemma two_D_le (c : ℝ) (hc : 0 < c) (t : ℕ) :
    2 * ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fG κ r) t H) ∂(seqMeasure κ t) ≤
      ENNReal.ofReal c * ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H) ∂(seqMeasure κ t) +
      ENNReal.ofReal (1 / c) *
        ∫⁻ H, dft κ r t H * ENNReal.ofReal (prodR (fB r) t H) ∂(seqMeasure κ t) := by
  have mS := mofr (measurable_fS κ hr) t
  have mB := mofr (measurable_fB (r := r) hr) t
  have mT := measurable_hT κ hr t
  have m1 : Measurable (fun H => hT κ r t H * ENNReal.ofReal (prodR (fG κ r) t H)) :=
    mT.mul (mofr (measurable_fG κ hr) t)
  have m2 : Measurable (fun H => hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H)) := mT.mul mS
  have m3 : Measurable (fun H => dft κ r t H * ENNReal.ofReal (prodR (fB r) t H)) :=
    (measurable_dft κ hr t).mul mB
  have m4 : Measurable (fun H => ENNReal.ofReal c *
      (hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H))) := m2.const_mul _
  rw [← lintegral_const_mul _ m1, ← lintegral_const_mul _ m2, ← lintegral_const_mul _ m3,
    ← lintegral_add_left m4]
  refine lintegral_mono (fun H => ?_)
  have hS0 := prodR_nonneg (fS κ r) (fS_nonneg κ hr0 hr1) t H
  have hB0 := prodR_nonneg (fB r) (fB_nonneg hr1) t H
  have hreal := two_sqrt_mul_le hS0 hB0 hc
  have hG : prodR (fG κ r) t H = Real.sqrt (prodR (fS κ r) t H * prodR (fB r) t H) :=
    prodR_fG_eq κ hr0 hr1 t H
  have key : 2 * ENNReal.ofReal (prodR (fG κ r) t H) ≤
      ENNReal.ofReal c * ENNReal.ofReal (prodR (fS κ r) t H) +
        ENNReal.ofReal (1 / c) * ENNReal.ofReal (prodR (fB r) t H) := by
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [this, ← ENNReal.ofReal_mul (by norm_num), hG]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : 1 / c * prodR (fB r) t H = prodR (fB r) t H / c := by ring
    rw [e]; exact hreal
  calc 2 * (hT κ r t H * ENNReal.ofReal (prodR (fG κ r) t H))
      = hT κ r t H * (2 * ENNReal.ofReal (prodR (fG κ r) t H)) := by ring
    _ ≤ hT κ r t H * (ENNReal.ofReal c * ENNReal.ofReal (prodR (fS κ r) t H) +
        ENNReal.ofReal (1 / c) * ENNReal.ofReal (prodR (fB r) t H)) := by gcongr
    _ ≤ ENNReal.ofReal c * (hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H)) +
        ENNReal.ofReal (1 / c) * (dft κ r t H * ENNReal.ofReal (prodR (fB r) t H)) := by
      rw [mul_add]
      have e1 : hT κ r t H * (ENNReal.ofReal c * ENNReal.ofReal (prodR (fS κ r) t H)) =
          ENNReal.ofReal c * (hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H)) := by ring
      have e2 : hT κ r t H * (ENNReal.ofReal (1 / c) * ENNReal.ofReal (prodR (fB r) t H)) ≤
          ENNReal.ofReal (1 / c) * (dft κ r t H * ENNReal.ofReal (prodR (fB r) t H)) := by
        calc hT κ r t H * (ENNReal.ofReal (1 / c) * ENNReal.ofReal (prodR (fB r) t H))
            ≤ dft κ r t H * (ENNReal.ofReal (1 / c) * ENNReal.ofReal (prodR (fB r) t H)) := by
              gcongr; exact hT_le_dft κ t H
          _ = _ := by ring
      rw [e1]; exact add_le_add le_rfl e2

include hr hr0 hr1 hκ in
lemma W_le (c : ℝ) (hc : 0 < c) :
    ∫⁻ H, ENNReal.ofReal |prodR (fS κ r) T H - prodR (fB r) T H| ∂(seqMeasure κ T) +
      ENNReal.ofReal c * ∫⁻ H, ENNReal.ofReal (prodR (fG κ r) T H) ∂(seqMeasure κ T) ≤
      ENNReal.ofReal (c / 2 + 1 / c) * 2 := by
  have mS := mofr (measurable_fS κ hr) T
  have mB := mofr (measurable_fB (r := r) hr) T
  have mAbs : Measurable (fun H => ENNReal.ofReal |prodR (fS κ r) T H - prodR (fB r) T H|) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_prodR _ (measurable_fS κ hr) T).sub
        (measurable_prodR _ (measurable_fB hr) T)).abs)
  have h2 : (2 : ℝ≥0∞) = ∫⁻ H, ENNReal.ofReal (prodR (fS κ r) T H) ∂(seqMeasure κ T) +
      ∫⁻ H, ENNReal.ofReal (prodR (fB r) T H) ∂(seqMeasure κ T) := by
    rw [mass_S κ hr hr0 hr1 hκ, mass_B κ hr hr1 hκ]; norm_num
  have mSB : Measurable (fun H => ENNReal.ofReal (prodR (fS κ r) T H) +
      ENNReal.ofReal (prodR (fB r) T H)) := mS.add mB
  rw [h2, ← lintegral_add_left mS, ← lintegral_const_mul _ (mofr (measurable_fG κ hr) T),
    ← lintegral_add_left mAbs, ← lintegral_const_mul _ mSB]
  refine lintegral_mono (fun H => ?_)
  have hS0 := prodR_nonneg (fS κ r) (fS_nonneg κ hr0 hr1) T H
  have hB0 := prodR_nonneg (fB r) (fB_nonneg hr1) T H
  have hreal := abs_sub_add_le hS0 hB0 hc
  have hG : prodR (fG κ r) T H = Real.sqrt (prodR (fS κ r) T H * prodR (fB r) T H) :=
    prodR_fG_eq κ hr0 hr1 T H
  rw [← hG] at hreal
  have hG0 := prodR_nonneg (fG κ r) (fG_nonneg κ hr1) T H
  rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity),
    ← ENNReal.ofReal_add hS0 hB0, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

end Main

end KA

variable {X : Type*} [MeasurableSpace X]

open KA in
/-- **Log-free change of measure for sequential densities.**
`λ_t = seqMeasure κ t`; `P = λ_T` with density `∏ r(x_i)`, `Q = λ_T` with density `∏ (1 - r(x_i))`.
If one round has `∫ r dκ = ∫ (1-r) dκ = 1`, and the expected (under `Q`) sum of the per-round
"Hellinger" defects `1 - ∫ √(r(1-r)) dκ_t` is at most `δ`, then `|P(A) - Q(A)| ≤ 5 δ^{1/4} + 4 δ`. -/
theorem seq_density_tv (κ : (t : ℕ) → Kernel (Fin t → X) X) [∀ t, IsFiniteKernel (κ t)]
    (r : X → ℝ) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1) (T : ℕ)
    (hκ : ∀ t < T, ∀ᵐ H ∂(seqMeasure κ t),
      ∫⁻ x, ENNReal.ofReal (r x) ∂(κ t H) = 1 ∧ ∫⁻ x, ENNReal.ofReal (1 - r x) ∂(κ t H) = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hdelta : ∑ t ∈ Finset.range T, ∫⁻ H, ENNReal.ofReal (∏ i, (1 - r (H i))) *
        (1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(κ t H)) ∂(seqMeasure κ t)
      ≤ ENNReal.ofReal δ)
    {A : Set (Fin T → X)} (hA : MeasurableSet A) :
    |(((seqMeasure κ T).withDensity (fun h => ENNReal.ofReal (∏ i, r (h i)))) A).toReal -
      (((seqMeasure κ T).withDensity (fun h => ENNReal.ofReal (∏ i, (1 - r (h i))))) A).toReal|
      ≤ 5 * δ ^ ((1 : ℝ) / 4) + 4 * δ := by
  have hPd : (fun h : Fin T → X => ENNReal.ofReal (∏ i, r (h i))) =
      fun h => ENNReal.ofReal (prodR (fA r) T h) := by
    funext h; rw [show prodR (fA r) T h = ∏ i, r (h i) from prodR_const_eq r T h]
  have hQd : (fun h : Fin T → X => ENNReal.ofReal (∏ i, (1 - r (h i)))) =
      fun h => ENNReal.ofReal (prodR (fB r) T h) := by
    funext h; rw [show prodR (fB r) T h = ∏ i, (1 - r (h i)) from
      prodR_const_eq (fun x => 1 - r x) T h]
  rw [hPd, hQd]
  set lam := seqMeasure κ T with hlam
  set P := lam.withDensity (fun h => ENNReal.ofReal (prodR (fA r) T h)) with hP
  set Q := lam.withDensity (fun h => ENNReal.ofReal (prodR (fB r) T h)) with hQ
  set Pt := lam.withDensity (fun h => ENNReal.ofReal (prodR (fS κ r) T h)) with hPt
  set W := ∫⁻ h, ENNReal.ofReal |prodR (fS κ r) T h - prodR (fB r) T h| ∂lam with hW
  have mB := mofr (measurable_fB (r := r) hr) T
  have mS := mofr (measurable_fS κ hr) T
  -- comparison of the stopped law with `Q`
  have hPtQ : ∀ s, MeasurableSet s → Pt s ≤ Q s + W := by
    intro s hs
    rw [hPt, hQ, withDensity_apply _ hs, withDensity_apply _ hs]
    calc ∫⁻ h in s, ENNReal.ofReal (prodR (fS κ r) T h) ∂lam
        ≤ ∫⁻ h in s, (ENNReal.ofReal (prodR (fB r) T h) +
            ENNReal.ofReal |prodR (fS κ r) T h - prodR (fB r) T h|) ∂lam := by
          refine lintegral_mono (fun h => ?_)
          rw [← ENNReal.ofReal_add (prodR_nonneg _ (fB_nonneg hr1) T h) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (prodR (fS κ r) T h - prodR (fB r) T h)])
      _ = ∫⁻ h in s, ENNReal.ofReal (prodR (fB r) T h) ∂lam +
            ∫⁻ h in s, ENNReal.ofReal |prodR (fS κ r) T h - prodR (fB r) T h| ∂lam :=
          lintegral_add_left mB _
      _ ≤ _ := add_le_add le_rfl (setLIntegral_le_lintegral _ _)
  have hQPt : ∀ s, MeasurableSet s → Q s ≤ Pt s + W := by
    intro s hs
    rw [hPt, hQ, withDensity_apply _ hs, withDensity_apply _ hs]
    calc ∫⁻ h in s, ENNReal.ofReal (prodR (fB r) T h) ∂lam
        ≤ ∫⁻ h in s, (ENNReal.ofReal (prodR (fS κ r) T h) +
            ENNReal.ofReal |prodR (fS κ r) T h - prodR (fB r) T h|) ∂lam := by
          refine lintegral_mono (fun h => ?_)
          rw [← ENNReal.ofReal_add (prodR_nonneg _ (fS_nonneg κ hr0 hr1) T h) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (prodR (fS κ r) T h - prodR (fB r) T h)])
      _ = ∫⁻ h in s, ENNReal.ofReal (prodR (fS κ r) T h) ∂lam +
            ∫⁻ h in s, ENNReal.ofReal |prodR (fS κ r) T h - prodR (fB r) T h| ∂lam :=
          lintegral_add_left mS _
      _ ≤ _ := add_le_add le_rfl (setLIntegral_le_lintegral _ _)
  -- the good event
  set E := {h : Fin T → X | cumR κ r T h ≤ 1 / 2} with hEdef
  have hE : MeasurableSet E := measurableSet_le (measurable_cumR κ hr T) measurable_const
  have hPE : ∀ s, MeasurableSet s → s ⊆ E → P s = Pt s := by
    intro s hs hsE
    rw [hP, hPt, withDensity_apply _ hs, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs (fun h hh => ?_)
    have := prodR_fS_eq_of_cumR_le κ (r := r) T h (hsE hh)
    simp only [this]; rfl
  -- Markov bound for the bad event under `Q`
  have hQEc : Q Eᶜ ≤ ENNReal.ofReal (2 * δ) := by
    rw [hQ, withDensity_apply _ hE.compl]
    have hcum := lintegral_cumR_B κ hr hr1 hκ
    have hsum : ∑ t ∈ Finset.range T,
        ∫⁻ H, dft κ r t H * ENNReal.ofReal (prodR (fB r) t H) ∂(seqMeasure κ t) ≤ ENNReal.ofReal δ := by
      rw [sum_dft_B_eq κ T]; exact hdelta
    have mC : Measurable (fun h => ENNReal.ofReal (cumR κ r T h) * ENNReal.ofReal (prodR (fB r) T h)) :=
      (ENNReal.measurable_ofReal.comp (measurable_cumR κ hr T)).mul mB
    calc ∫⁻ h in Eᶜ, ENNReal.ofReal (prodR (fB r) T h) ∂lam
        ≤ ∫⁻ h in Eᶜ, ENNReal.ofReal 2 *
            (ENNReal.ofReal (cumR κ r T h) * ENNReal.ofReal (prodR (fB r) T h)) ∂lam := by
          refine setLIntegral_mono' hE.compl (fun h hh => ?_)
          have hc : 1 / 2 < cumR κ r T h := by simpa [hEdef] using hh
          have hB0 := prodR_nonneg _ (fB_nonneg hr1) T h
          rw [← ENNReal.ofReal_mul (cumR_nonneg κ r T h), ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ ≤ ∫⁻ h, ENNReal.ofReal 2 *
            (ENNReal.ofReal (cumR κ r T h) * ENNReal.ofReal (prodR (fB r) T h)) ∂lam :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal 2 * ∫⁻ h, ENNReal.ofReal (cumR κ r T h) *
            ENNReal.ofReal (prodR (fB r) T h) ∂lam := lintegral_const_mul _ mC
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal δ := by rw [hcum]; gcongr
      _ = ENNReal.ofReal (2 * δ) := (ENNReal.ofReal_mul (by norm_num)).symm
  -- total masses
  have hPu : P Set.univ = 1 := by
    rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact mass_A κ hr hr0 hκ
  have hQu : Q Set.univ = 1 := by
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact mass_B κ hr hr1 hκ
  have hPtu : Pt Set.univ = 1 := by
    rw [hPt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact mass_S κ hr hr0 hr1 hκ
  have hPfin : ∀ s, P s ≠ ⊤ := fun s => ne_top_of_le_ne_top (by rw [hPu]; exact ENNReal.one_ne_top)
    (measure_mono (Set.subset_univ s))
  have hQfin : ∀ s, Q s ≠ ⊤ := fun s => ne_top_of_le_ne_top (by rw [hQu]; exact ENNReal.one_ne_top)
    (measure_mono (Set.subset_univ s))
  have hPtfin : ∀ s, Pt s ≠ ⊤ := fun s => ne_top_of_le_ne_top (by rw [hPtu]; exact ENNReal.one_ne_top)
    (measure_mono (Set.subset_univ s))
  have hPEc : P Eᶜ = Pt Eᶜ := by
    rw [measure_compl hE (hPfin E), measure_compl hE (hPtfin E), hPu, hPtu, hPE E hE subset_rfl]
  -- W finite
  have hWfin : W ≠ ⊤ := by
    have := W_le κ hr hr0 hr1 hκ 1 one_pos
    refine ne_top_of_le_ne_top ?_ (le_trans le_self_add this)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  obtain ⟨Wr, hWr0, hWeq⟩ : ∃ w : ℝ, 0 ≤ w ∧ W = ENNReal.ofReal w :=
    ⟨W.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hWfin).symm⟩
  have hAE : MeasurableSet (A ∩ E) := hA.inter hE
  -- (i)
  have hi : P A ≤ Q A + ENNReal.ofReal (2 * Wr + 2 * δ) := by
    have h1 : P A ≤ P (A ∩ E) + P Eᶜ := by
      calc P A ≤ P ((A ∩ E) ∪ Eᶜ) := measure_mono (fun h hh => by
            by_cases hhE : h ∈ E
            · exact Or.inl ⟨hh, hhE⟩
            · exact Or.inr hhE)
        _ ≤ _ := measure_union_le _ _
    rw [hPE _ hAE Set.inter_subset_right, hPEc] at h1
    calc P A ≤ _ := h1
      _ ≤ (Q (A ∩ E) + W) + (Q Eᶜ + W) := add_le_add (hPtQ _ hAE) (hPtQ _ hE.compl)
      _ ≤ (Q A + W) + (ENNReal.ofReal (2 * δ) + W) :=
          add_le_add (add_le_add (measure_mono Set.inter_subset_left) le_rfl)
            (add_le_add hQEc le_rfl)
      _ = Q A + ENNReal.ofReal (2 * Wr + 2 * δ) := by
          rw [hWeq, show 2 * Wr + 2 * δ = Wr + (2 * δ + Wr) by ring,
            ENNReal.ofReal_add hWr0 (by positivity), ENNReal.ofReal_add (by positivity) hWr0]
          ring
  -- (ii)
  have hii : Q A ≤ P A + ENNReal.ofReal (Wr + 2 * δ) := by
    have h1 : Q A ≤ Q (A ∩ E) + Q Eᶜ := by
      calc Q A ≤ Q ((A ∩ E) ∪ Eᶜ) := measure_mono (fun h hh => by
            by_cases hhE : h ∈ E
            · exact Or.inl ⟨hh, hhE⟩
            · exact Or.inr hhE)
        _ ≤ _ := measure_union_le _ _
    calc Q A ≤ _ := h1
      _ ≤ (Pt (A ∩ E) + W) + ENNReal.ofReal (2 * δ) := add_le_add (hQPt _ hAE) hQEc
      _ = (P (A ∩ E) + W) + ENNReal.ofReal (2 * δ) := by rw [hPE _ hAE Set.inter_subset_right]
      _ ≤ (P A + W) + ENNReal.ofReal (2 * δ) :=
          add_le_add (add_le_add (measure_mono Set.inter_subset_left) le_rfl) le_rfl
      _ = P A + ENNReal.ofReal (Wr + 2 * δ) := by
          rw [hWeq, add_assoc, ENNReal.ofReal_add hWr0 (by positivity)]
  -- real versions
  have hri : (P A).toReal ≤ (Q A).toReal + (2 * Wr + 2 * δ) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hQfin A, ENNReal.ofReal_ne_top⟩) hi
    rwa [ENNReal.toReal_add (hQfin A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at this
  have hrii : (Q A).toReal ≤ (P A).toReal + (Wr + 2 * δ) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hPfin A, ENNReal.ofReal_ne_top⟩) hii
    rwa [ENNReal.toReal_add (hPfin A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at this
  -- the bound on `W`
  set BC := ∫⁻ H, ENNReal.ofReal (prodR (fG κ r) T H) ∂(seqMeasure κ T) with hBC
  set Dsum := ∑ u ∈ Finset.range T,
    ∫⁻ H, hT κ r u H * ENNReal.ofReal (prodR (fG κ r) u H) ∂(seqMeasure κ u) with hDsum
  have htel : BC + Dsum = 1 := telescope κ hr hr0 hr1 hκ T le_rfl
  have hBCfin : BC ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (htel ▸ le_self_add)
  have hDfin : Dsum ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (htel ▸ le_add_self)
  have htelr : BC.toReal + Dsum.toReal = 1 := by
    rw [← ENNReal.toReal_add hBCfin hDfin, htel]; rfl
  have hD : ∀ c' : ℝ, 0 < c' → Dsum.toReal ≤ (c' / 2 + δ / c') / 2 := by
    intro c' hc'
    have hsumY : ∑ t ∈ Finset.range T,
        ∫⁻ H, dft κ r t H * ENNReal.ofReal (prodR (fB r) t H) ∂(seqMeasure κ t) ≤ ENNReal.ofReal δ := by
      rw [sum_dft_B_eq κ T]; exact hdelta
    have h2 : 2 * Dsum ≤ ENNReal.ofReal (c' / 2 + δ / c') := by
      rw [hDsum, Finset.mul_sum]
      calc ∑ t ∈ Finset.range T, 2 * ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fG κ r) t H)
            ∂(seqMeasure κ t)
          ≤ ∑ t ∈ Finset.range T, (ENNReal.ofReal c' *
              ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H) ∂(seqMeasure κ t) +
            ENNReal.ofReal (1 / c') *
              ∫⁻ H, dft κ r t H * ENNReal.ofReal (prodR (fB r) t H) ∂(seqMeasure κ t)) :=
            Finset.sum_le_sum (fun t _ => two_D_le κ hr hr0 hr1 c' hc' t)
        _ = ENNReal.ofReal c' * ∑ t ∈ Finset.range T,
              ∫⁻ H, hT κ r t H * ENNReal.ofReal (prodR (fS κ r) t H) ∂(seqMeasure κ t) +
            ENNReal.ofReal (1 / c') * ∑ t ∈ Finset.range T,
              ∫⁻ H, dft κ r t H * ENNReal.ofReal (prodR (fB r) t H) ∂(seqMeasure κ t) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ ENNReal.ofReal c' * ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / c') * ENNReal.ofReal δ :=
            add_le_add (by gcongr; exact sum_hT_S_le κ hr hr0 hr1 hκ) (by gcongr)
        _ = ENNReal.ofReal (c' / 2 + δ / c') := by
            rw [← ENNReal.ofReal_mul hc'.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    norm_num at this
    linarith
  have hWb : ∀ c : ℝ, 0 < c → Wr ≤ c * Dsum.toReal + 2 / c := by
    intro c hc
    have h := W_le κ hr hr0 hr1 hκ c hc
    have hne : ENNReal.ofReal (c / 2 + 1 / c) * 2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
    have := ENNReal.toReal_mono hne h
    rw [ENNReal.toReal_add hWfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBCfin),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_ofReal (by positivity)] at this
    norm_num at this
    have e : (c / 2 + c⁻¹) * 2 = c + 2 / c := by field_simp; try ring
    rw [hWeq, ENNReal.toReal_ofReal hWr0] at this
    have h3 : c * BC.toReal + c * Dsum.toReal = c := by rw [← mul_add, htelr, mul_one]
    linarith
  have hfin : 2 * Wr ≤ 5 * δ ^ ((1 : ℝ) / 4) := by
    refine final_arith hWr0 hδ (fun c c' hc hc' => ?_)
    have := hWb c hc
    have := mul_le_mul_of_nonneg_left (hD c' hc') hc.le
    linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

lemma le_sqrt_mul_of_forall {X P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ s : ℝ, 0 < s → X ≤ (s * P + Q / s) / 2) : X ≤ Real.sqrt (P * Q) := by
  rcases hP.eq_or_lt with hP0 | hPpos
  · subst hP0
    simp only [zero_mul, Real.sqrt_zero]
    by_contra hX
    push Not at hX
    have hs : 0 < Q / X + 1 := by positivity
    have h1 := h (Q / X + 1) hs
    rw [mul_zero, zero_add] at h1
    have h2 : Q / (Q / X + 1) < 2 * X := by
      rw [div_lt_iff₀ hs]
      have : X * (Q / X) = Q := by field_simp
      nlinarith
    linarith
  rcases hQ.eq_or_lt with hQ0 | hQpos
  · subst hQ0
    simp only [mul_zero, Real.sqrt_zero]
    by_contra hX
    push Not at hX
    have hs : 0 < X / P := by positivity
    have h1 := h (X / P) hs
    rw [zero_div, add_zero, div_mul_cancel₀ _ hPpos.ne'] at h1
    linarith
  · have hp := Real.sqrt_pos.2 hPpos
    have hq := Real.sqrt_pos.2 hQpos
    have hs : 0 < Real.sqrt Q / Real.sqrt P := by positivity
    have h1 := h _ hs
    have eP : P = Real.sqrt P ^ 2 := (Real.sq_sqrt hP).symm
    have eQ : Q = Real.sqrt Q ^ 2 := (Real.sq_sqrt hQ).symm
    have e : (Real.sqrt Q / Real.sqrt P * P + Q / (Real.sqrt Q / Real.sqrt P)) / 2
        = Real.sqrt P * Real.sqrt Q := by
      rw [eP, eQ]
      rw [Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
      field_simp
      ring
    rw [Real.sqrt_mul hP]
    linarith

lemma cell_bound {x h r : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hh : 0 ≤ h) (hxr : x ≤ r)
    (hrx : r ≤ x + h) (hr1 : r ≤ 1) :
    Real.sqrt ((x + h) * (1 - x)) ≤ Real.sqrt (r * (1 - r)) + Real.sqrt h := by
  have hr0 : 0 ≤ r := le_trans hx0 hxr
  have key : (x + h) * (1 - x) ≤ r * (1 - r) + h := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxr) (sub_nonneg.2 hr1),
      mul_nonneg hx0 (sub_nonneg.2 hrx), mul_nonneg hx0 hh]
  calc Real.sqrt ((x + h) * (1 - x)) ≤ Real.sqrt (r * (1 - r) + h) := Real.sqrt_le_sqrt key
    _ ≤ Real.sqrt (r * (1 - r)) + Real.sqrt h := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 := Real.sq_sqrt (mul_nonneg hr0 (sub_nonneg.2 hr1))
      have h2 := Real.sq_sqrt hh
      nlinarith [Real.sqrt_nonneg (r * (1 - r)), Real.sqrt_nonneg h]

section Dens
variable {Z : Type*} [MeasurableSpace Z]

lemma dens_sum_ae (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ᵐ z ∂(μ + ν), (μ.rnDeriv (μ + ν) z).toReal + (ν.rnDeriv (μ + ν) z).toReal = 1 := by
  filter_upwards [Measure.rnDeriv_add μ ν (μ + ν), Measure.rnDeriv_self (μ + ν),
    Measure.rnDeriv_lt_top μ (μ + ν), Measure.rnDeriv_lt_top ν (μ + ν)] with z h1 h2 h3 h4
  rw [← ENNReal.toReal_add h3.ne h4.ne]
  rw [Pi.add_apply] at h1
  rw [← h1, h2]; simp

/-- quantization cells -/
def qcell (r : Z → ℝ) (n k : ℕ) : Set Z := r ⁻¹' Set.Ico ((k : ℝ) / n) ((k + 1) / n)

lemma mem_qcell_iff (r : Z → ℝ) (hr0 : ∀ z, 0 ≤ r z) {n : ℕ} (hn : 0 < n) (k : ℕ) (z : Z) :
    z ∈ qcell r n k ↔ k = ⌊(n : ℝ) * r z⌋₊ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [qcell, Set.mem_preimage, Set.mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn']
  rw [eq_comm, Nat.floor_eq_iff (mul_nonneg hn'.le (hr0 z))]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma sum_indicator_qcell (r : Z → ℝ) (hr0 : ∀ z, 0 ≤ r z) (hr1 : ∀ z, r z ≤ 1) {n : ℕ}
    (hn : 0 < n) (f : Z → ℝ) (z : Z) :
    ∑ k ∈ Finset.range (n + 1), (qcell r n k).indicator f z = f z := by
  have hk0 : ⌊(n : ℝ) * r z⌋₊ ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc ⌊(n : ℝ) * r z⌋₊ ≤ ⌊(n : ℝ)⌋₊ :=
          Nat.floor_le_floor (by nlinarith [hr1 z, (Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      _ = n := Nat.floor_natCast n
  rw [Finset.sum_eq_single_of_mem _ hk0]
  · rw [Set.indicator_of_mem ((mem_qcell_iff r hr0 hn _ z).2 rfl)]
  · intro k _ hk
    rw [Set.indicator_of_notMem (fun h => hk ((mem_qcell_iff r hr0 hn k z).1 h))]

lemma integral_eq_sum_qcell (lam : Measure Z) (r : Z → ℝ) (hr : Measurable r)
    (hr0 : ∀ z, 0 ≤ r z) (hr1 : ∀ z, r z ≤ 1) {n : ℕ} (hn : 0 < n) {f : Z → ℝ}
    (hf : Integrable f lam) :
    ∫ z, f z ∂lam = ∑ k ∈ Finset.range (n + 1), ∫ z in qcell r n k, f z ∂lam := by
  have hm : ∀ k, MeasurableSet (qcell r n k) := fun k => hr measurableSet_Ico
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ (fun k _ => hf.indicator (hm k))]
  congr 1; funext z
  exact (sum_indicator_qcell r hr0 hr1 hn f z).symm

end Dens

section BC
variable {Z : Type*} [MeasurableSpace Z]

lemma amgm_sqrt {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    Real.sqrt a * Real.sqrt b ≤ (s * a + b / s) / 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have key : 0 ≤ (s * Real.sqrt a - Real.sqrt b) ^ 2 / s := by positivity
  have e : (s * Real.sqrt a - Real.sqrt b) ^ 2 / s =
      s * Real.sqrt a ^ 2 + Real.sqrt b ^ 2 / s - 2 * (Real.sqrt a * Real.sqrt b) := by
    field_simp
    ring
  rw [e, h1, h2] at key
  linarith

lemma integrable_sqrt_mul_sqrt (lam : Measure Z) {a b : Z → ℝ} (ha : Integrable a lam)
    (hb : Integrable b lam) (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z) :
    Integrable (fun z => Real.sqrt (a z) * Real.sqrt (b z)) lam := by
  refine Integrable.mono' (ha.add hb) ?_ (ae_of_all _ fun z => ?_)
  · exact (ha.aestronglyMeasurable.aemeasurable.sqrt.mul
      hb.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := amgm_sqrt (ha0 z) (hb0 z) one_pos
    simp only [one_mul, div_one, Pi.add_apply] at this ⊢
    linarith [ha0 z, hb0 z]

/-- the per-`n` bound `BC ≤ β + 2 √(1/n)` -/
lemma bc_le_beta (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Z → ℝ) (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z) (hr1 : ∀ z, r z ≤ 1)
    (hsec : ∀ a b : ℚ,
      (μ (r ⁻¹' Set.Ico (a : ℝ) b) = ∫⁻ z in r ⁻¹' Set.Ico (a : ℝ) b, ENNReal.ofReal (r z) ∂(μ + ν) ∧
       ν (r ⁻¹' Set.Ico (a : ℝ) b) =
        ∫⁻ z in r ⁻¹' Set.Ico (a : ℝ) b, ENNReal.ofReal (1 - r z) ∂(μ + ν)))
    {n : ℕ} (hn : 0 < n) :
    ∫ z, Real.sqrt (μ.rnDeriv (μ + ν) z).toReal * Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ∂(μ + ν)
      ≤ ∫ z, Real.sqrt (r z * (1 - r z)) ∂(μ + ν) + 2 * Real.sqrt (1 / n) := by
  set lam := μ + ν with hlam
  set a : Z → ℝ := fun z => (μ.rnDeriv lam z).toReal with ha_def
  set b : Z → ℝ := fun z => (ν.rnDeriv lam z).toReal with hb_def
  have hμ : μ ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have ha : Integrable a lam := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b lam := Measure.integrable_toReal_rnDeriv
  have ha0 : ∀ z, 0 ≤ a z := fun z => ENNReal.toReal_nonneg
  have hb0 : ∀ z, 0 ≤ b z := fun z => ENNReal.toReal_nonneg
  have hab : Integrable (fun z => Real.sqrt (a z) * Real.sqrt (b z)) lam :=
    integrable_sqrt_mul_sqrt lam ha hb ha0 hb0
  have hrm : Measurable (fun z => Real.sqrt (r z * (1 - r z))) :=
    (hr.mul (measurable_const.sub hr)).sqrt
  have hβ : Integrable (fun z => Real.sqrt (r z * (1 - r z))) lam := by
    refine Integrable.of_bound hrm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith [hr0 z, hr1 z])
  have h1 : Integrable (fun _ : Z => (1 : ℝ)) lam := integrable_const 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := 1 / n with hh_def
  have hh0 : 0 ≤ h := by positivity
  -- per-cell bound
  have cell : ∀ k ∈ Finset.range (n + 1),
      ∫ z in qcell r n k, Real.sqrt (a z) * Real.sqrt (b z) ∂lam ≤
        ∫ z in qcell r n k, Real.sqrt (r z * (1 - r z)) ∂lam +
          Real.sqrt h * ∫ z in qcell r n k, (1 : ℝ) ∂lam := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    set C := qcell r n k with hC
    have hCm : MeasurableSet C := hr measurableSet_Ico
    set x : ℝ := (k : ℝ) / n with hx_def
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx_def, div_le_one hn']; exact_mod_cast hkn
    have hxh : x + h = ((k : ℝ) + 1) / n := by rw [hx_def, hh_def]; ring
    have hmemC : ∀ z ∈ C, x ≤ r z ∧ r z ≤ x + h := by
      intro z hz
      simp only [hC, qcell, Set.mem_preimage, Set.mem_Ico] at hz
      exact ⟨hz.1, by rw [hxh]; exact hz.2.le⟩
    set P := μ.real C
    set Q := ν.real C
    set m := lam.real C
    have hm_eq : ∫ z in C, (1 : ℝ) ∂lam = m := by simp [m]
    have hP : ∫ z in C, a z ∂lam = P := Measure.setIntegral_toReal_rnDeriv hμ C
    have hQ : ∫ z in C, b z ∂lam = Q := Measure.setIntegral_toReal_rnDeriv hν C
    -- sections
    have hs := hsec ((k : ℚ) / n) (((k : ℚ) + 1) / n)
    have eC : r ⁻¹' Set.Ico (((((k : ℚ) / n : ℚ)) : ℝ)) ((((k : ℚ) + 1) / n : ℚ) : ℝ) = C := by
      simp [hC, qcell]
    rw [eC] at hs
    have hPr : P = ∫ z in C, r z ∂lam := by
      simp only [P, measureReal_def, hs.1]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => hr0 z)
        hr.aestronglyMeasurable]
    have hQr : Q = ∫ z in C, (1 - r z) ∂lam := by
      simp only [Q, measureReal_def, hs.2]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sub_nonneg.2 (hr1 z))
        (measurable_const.sub hr).aestronglyMeasurable]
    have hP0 : 0 ≤ P := measureReal_nonneg
    have hQ0 : 0 ≤ Q := measureReal_nonneg
    have hm0 : 0 ≤ m := measureReal_nonneg
    have hrint : IntegrableOn r C lam := by
      refine (Integrable.of_bound hr.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)).integrableOn
      rw [Real.norm_eq_abs, abs_of_nonneg (hr0 z)]; exact hr1 z
    have hPle : P ≤ (x + h) * m := by
      rw [hPr, ← hm_eq, ← integral_const_mul]
      refine setIntegral_mono_on hrint (integrable_const _).integrableOn hCm (fun z hz => ?_)
      simpa using (hmemC z hz).2
    have hQle : Q ≤ (1 - x) * m := by
      rw [hQr, ← hm_eq, ← integral_const_mul]
      refine setIntegral_mono_on ((integrable_const _).integrableOn.sub hrint)
        (integrable_const _).integrableOn hCm (fun z hz => ?_)
      simp only [mul_one]; linarith [(hmemC z hz).1]
    -- step 1: CS
    have step1 : ∫ z in C, Real.sqrt (a z) * Real.sqrt (b z) ∂lam ≤ Real.sqrt (P * Q) := by
      refine le_sqrt_mul_of_forall hP0 hQ0 (fun s hs0 => ?_)
      calc ∫ z in C, Real.sqrt (a z) * Real.sqrt (b z) ∂lam
          ≤ ∫ z in C, (s * a z + b z / s) / 2 ∂lam := by
            refine setIntegral_mono hab.integrableOn ?_ (fun z => amgm_sqrt (ha0 z) (hb0 z) hs0)
            exact (((ha.const_mul s).add (hb.div_const s)).div_const 2).integrableOn
        _ = (s * P + Q / s) / 2 := by
            rw [integral_div, integral_add (ha.const_mul s).integrableOn (hb.div_const s).integrableOn,
              integral_const_mul, integral_div, hP, hQ]
    -- step 2
    have step2 : Real.sqrt (P * Q) ≤ m * Real.sqrt ((x + h) * (1 - x)) := by
      calc Real.sqrt (P * Q) ≤ Real.sqrt (((x + h) * m) * ((1 - x) * m)) :=
            Real.sqrt_le_sqrt (mul_le_mul hPle hQle hQ0 (by positivity))
        _ = m * Real.sqrt ((x + h) * (1 - x)) := by
            rw [show ((x + h) * m) * ((1 - x) * m) = m ^ 2 * ((x + h) * (1 - x)) by ring,
              Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm0]
    -- step 3
    have step3 : m * Real.sqrt ((x + h) * (1 - x)) ≤
        ∫ z in C, Real.sqrt (r z * (1 - r z)) ∂lam + Real.sqrt h * ∫ z in C, (1 : ℝ) ∂lam := by
      rw [hm_eq, ← hm_eq, ← integral_const_mul, ← integral_mul_const, ← integral_add hβ.integrableOn
        (integrable_const _).integrableOn]
      refine setIntegral_mono_on (integrable_const _).integrableOn
        (hβ.integrableOn.add (integrable_const _).integrableOn) hCm (fun z hz => ?_)
      have := cell_bound hx0 hx1 hh0 (hmemC z hz).1 (hmemC z hz).2 (hr1 z)
      simp only [mul_one, one_mul]
      linarith
    linarith
  calc ∫ z, Real.sqrt (a z) * Real.sqrt (b z) ∂lam
      = ∑ k ∈ Finset.range (n + 1), ∫ z in qcell r n k, Real.sqrt (a z) * Real.sqrt (b z) ∂lam :=
        integral_eq_sum_qcell lam r hr hr0 hr1 hn hab
    _ ≤ ∑ k ∈ Finset.range (n + 1), (∫ z in qcell r n k, Real.sqrt (r z * (1 - r z)) ∂lam +
          Real.sqrt h * ∫ z in qcell r n k, (1 : ℝ) ∂lam) := Finset.sum_le_sum cell
    _ = ∫ z, Real.sqrt (r z * (1 - r z)) ∂lam + Real.sqrt h * ∫ z, (1 : ℝ) ∂lam := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← integral_eq_sum_qcell lam r hr hr0 hr1 hn hβ,
          ← integral_eq_sum_qcell lam r hr hr0 hr1 hn h1]
    _ = ∫ z, Real.sqrt (r z * (1 - r z)) ∂lam + 2 * Real.sqrt h := by
        congr 1
        have : ∫ z, (1 : ℝ) ∂lam = 2 := by
          simp [lam, measureReal_def, ENNReal.toReal_add]; norm_num
        rw [this]; ring

end BC

section Main
variable {Z : Type*} [MeasurableSpace Z]

lemma integrable_sq_sqrt_sub (lam : Measure Z) {a b : Z → ℝ} (ha : Integrable a lam)
    (hb : Integrable b lam) (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z) :
    Integrable (fun z => (Real.sqrt (a z) - Real.sqrt (b z)) ^ 2) lam := by
  refine Integrable.mono' (ha.add hb) ?_ (ae_of_all _ fun z => ?_)
  · exact ((ha.aestronglyMeasurable.aemeasurable.sqrt.sub
      hb.aestronglyMeasurable.aemeasurable.sqrt).pow_const 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := Real.sq_sqrt (ha0 z)
    have h2 := Real.sq_sqrt (hb0 z)
    simp only [Pi.add_apply]
    nlinarith [Real.sqrt_nonneg (a z), Real.sqrt_nonneg (b z)]

/-- `D²_H(μ,ν) = ∫ (√a - √b)² d(μ+ν)` with real densities. -/
lemma hellingerSq_eq_ofReal (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSq μ ν = ENNReal.ofReal (∫ z, (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2 ∂(μ + ν)) := by
  rw [hellingerSq, ofReal_integral_eq_lintegral_ofReal
    (integrable_sq_sqrt_sub _ Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg))
    (ae_of_all _ fun _ => sq_nonneg _)]

/-- `∫ (√a - √b)² = 2 - 2 ∫ √a √b` -/
lemma integral_sq_sqrt_sub_eq (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ z, (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal - Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2
      ∂(μ + ν) = 2 - 2 * ∫ z, Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ∂(μ + ν) := by
  have hμ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have ha : Integrable (fun z => (μ.rnDeriv (μ + ν) z).toReal) (μ + ν) :=
    Measure.integrable_toReal_rnDeriv
  have hb : Integrable (fun z => (ν.rnDeriv (μ + ν) z).toReal) (μ + ν) :=
    Measure.integrable_toReal_rnDeriv
  have hab := integrable_sqrt_mul_sqrt (μ + ν) ha hb (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)
  have e : (fun z => (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal -
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) ^ 2) = fun z =>
      ((μ.rnDeriv (μ + ν) z).toReal + (ν.rnDeriv (μ + ν) z).toReal) -
        2 * (Real.sqrt (μ.rnDeriv (μ + ν) z).toReal * Real.sqrt (ν.rnDeriv (μ + ν) z).toReal) := by
    funext z
    have h1 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := μ.rnDeriv (μ + ν) z))
    have h2 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := ν.rnDeriv (μ + ν) z))
    nlinarith
  have hapb : Integrable (fun z => (μ.rnDeriv (μ + ν) z).toReal + (ν.rnDeriv (μ + ν) z).toReal)
      (μ + ν) := ha.add hb
  rw [e, integral_sub hapb (hab.const_mul 2), integral_add ha hb, integral_const_mul,
    Measure.integral_toReal_rnDeriv hμ, Measure.integral_toReal_rnDeriv hν]
  simp; ring

end Main

theorem one_sub_affinity_le {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Z → ℝ) (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z) (hr1 : ∀ z, r z ≤ 1)
    (hsec : ∀ a b : ℚ,
      (μ (r ⁻¹' Set.Ico (a : ℝ) b) = ∫⁻ z in r ⁻¹' Set.Ico (a : ℝ) b, ENNReal.ofReal (r z) ∂(μ + ν) ∧
       ν (r ⁻¹' Set.Ico (a : ℝ) b) =
        ∫⁻ z in r ⁻¹' Set.Ico (a : ℝ) b, ENNReal.ofReal (1 - r z) ∂(μ + ν)) ∧
      (μ (r ⁻¹' Set.Icc (a : ℝ) b) = ∫⁻ z in r ⁻¹' Set.Icc (a : ℝ) b, ENNReal.ofReal (r z) ∂(μ + ν) ∧
       ν (r ⁻¹' Set.Icc (a : ℝ) b) =
        ∫⁻ z in r ⁻¹' Set.Icc (a : ℝ) b, ENNReal.ofReal (1 - r z) ∂(μ + ν))) :
    1 - ∫⁻ z, ENNReal.ofReal (Real.sqrt (r z * (1 - r z))) ∂(μ + ν) ≤ hellingerSq μ ν / 2 := by
  have hrm : Measurable (fun z => Real.sqrt (r z * (1 - r z))) :=
    (hr.mul (measurable_const.sub hr)).sqrt
  have hβ : Integrable (fun z => Real.sqrt (r z * (1 - r z))) (μ + ν) := by
    refine Integrable.of_bound hrm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith [hr0 z, hr1 z])
  set β := ∫ z, Real.sqrt (r z * (1 - r z)) ∂(μ + ν) with hβ_def
  set BC := ∫ z, Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
        Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ∂(μ + ν) with hBC_def
  have hβ0 : 0 ≤ β := integral_nonneg (fun z => Real.sqrt_nonneg _)
  have hBC : BC ≤ β := by
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε ^ 2)
    have hn0' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hn0 : 0 < n := by exact_mod_cast hn0'
    have h1 := bc_le_beta μ ν r hr hr0 hr1 (fun a b => (hsec a b).1) hn0
    have h2 : Real.sqrt (1 / n) < ε / 2 := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ hn0']
      rw [div_lt_iff₀ (by positivity)] at hn
      nlinarith
    linarith
  rw [hellingerSq_eq_ofReal, integral_sq_sqrt_sub_eq, ← hBC_def,
    ← ofReal_integral_eq_lintegral_ofReal hβ (ae_of_all _ fun _ => Real.sqrt_nonneg _), ← hβ_def]
  calc 1 - ENNReal.ofReal β = ENNReal.ofReal (1 - β) := by
        rw [ENNReal.ofReal_sub 1 hβ0, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal ((2 - 2 * BC) / 2) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (2 - 2 * BC) / 2 := by
        rw [ENNReal.ofReal_div_of_pos two_pos]; simp

lemma abs_sub_le_sq_div {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t) :
    |a - b| ≤ (Real.sqrt a - Real.sqrt b) ^ 2 / (2 * t) + t := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  set u := Real.sqrt a; set w := Real.sqrt b
  have hu := Real.sqrt_nonneg a; have hw := Real.sqrt_nonneg b
  have e : |a - b| = |u - w| * (u + w) := by
    rw [← h1, ← h2, show u ^ 2 - w ^ 2 = (u - w) * (u + w) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ u + w)]
  have hw2 : (u + w) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u - w)]
  have key : |u - w| * (u + w) ≤ (u - w) ^ 2 / (2 * t) + t * (u + w) ^ 2 / 2 := by
    have : 0 ≤ (|u - w| - t * (u + w)) ^ 2 / (2 * t) := by positivity
    have e2 : (|u - w| - t * (u + w)) ^ 2 / (2 * t) =
        (u - w) ^ 2 / (2 * t) + t * (u + w) ^ 2 / 2 - |u - w| * (u + w) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  rw [e]; nlinarith

theorem sq_mean_sub_le_hellingerSq {O : Type*} [MeasurableSpace O] (μ ν : Measure (ℝ × O))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) = 1) (hν : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) = 1) :
    ENNReal.ofReal ((∫ z, z.1 ∂μ - ∫ z, z.1 ∂ν) ^ 2) ≤ hellingerSq μ ν := by
  set S : Set (ℝ × O) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  set c : ℝ × O → ℝ := fun z => max 0 (min z.1 1)
  have hc : Measurable c := measurable_const.max (measurable_fst.min measurable_const)
  have hcS : ∀ z ∈ S, c z = z.1 := by
    intro z hz
    simp only [S, Set.mem_prod, Set.mem_Icc] at hz
    simp only [c, min_eq_left hz.1.2, max_eq_right hz.1.1]
  have hμS : ∀ᵐ z ∂μ, z ∈ S := (prob_compl_eq_zero_iff hS).2 hμ
  have hνS : ∀ᵐ z ∂ν, z ∈ S := (prob_compl_eq_zero_iff hS).2 hν
  have eμ : ∫ z, z.1 ∂μ = ∫ z, (c z - 1 / 2) ∂μ + 1 / 2 := by
    rw [integral_sub (Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_))
      (integrable_const _)]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_add_cancel]
      exact integral_congr_ae (hμS.mono fun z hz => (hcS z hz).symm)
    · simp only [c, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [exact (by linarith [le_max_left 0 (min z.1 1)]);
        exact max_le zero_le_one (min_le_right _ _)]
  have eν : ∫ z, z.1 ∂ν = ∫ z, (c z - 1 / 2) ∂ν + 1 / 2 := by
    rw [integral_sub (Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_))
      (integrable_const _)]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_add_cancel]
      exact integral_congr_ae (hνS.mono fun z hz => (hcS z hz).symm)
    · simp only [c, Real.norm_eq_abs]
      rw [abs_le]; constructor <;> [exact (by linarith [le_max_left 0 (min z.1 1)]);
        exact max_le zero_le_one (min_le_right _ _)]
  set lam := μ + ν
  have hμl : μ ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνl : ν ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right' μ
  set a : ℝ × O → ℝ := fun z => (μ.rnDeriv lam z).toReal
  set b : ℝ × O → ℝ := fun z => (ν.rnDeriv lam z).toReal
  have ha : Integrable a lam := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b lam := Measure.integrable_toReal_rnDeriv
  have ha0 : ∀ z, 0 ≤ a z := fun z => ENNReal.toReal_nonneg
  have hb0 : ∀ z, 0 ≤ b z := fun z => ENNReal.toReal_nonneg
  set d : ℝ × O → ℝ := fun z => c z - 1 / 2
  have hdm : Measurable d := hc.sub measurable_const
  have hdb : ∀ z, |d z| ≤ 1 / 2 := by
    intro z; simp only [d, c]; rw [abs_le]
    constructor <;> [linarith [le_max_left 0 (min z.1 1)];
      linarith [max_le zero_le_one (min_le_right z.1 1)]]
  have had : Integrable (fun z => a z * d z) lam :=
    ha.mul_bdd hdm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact (hdb z).trans (by norm_num : (1:ℝ)/2 ≤ 1/2))
  have hbd : Integrable (fun z => b z * d z) lam :=
    hb.mul_bdd hdm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact (hdb z).trans (by norm_num : (1:ℝ)/2 ≤ 1/2))
  have eΔ : ∫ z, z.1 ∂μ - ∫ z, z.1 ∂ν = ∫ z, (a z - b z) * d z ∂lam := by
    rw [eμ, eν, ← integral_toReal_rnDeriv_mul hμl, ← integral_toReal_rnDeriv_mul hνl]
    simp_rw [sub_mul]
    rw [integral_sub had hbd]
    ring
  set Δ := ∫ z, z.1 ∂μ - ∫ z, z.1 ∂ν
  set H := ∫ z, (Real.sqrt (a z) - Real.sqrt (b z)) ^ 2 ∂lam with hH_def
  have hHint := integrable_sq_sqrt_sub lam ha hb ha0 hb0
  have hH0 : 0 ≤ H := integral_nonneg (fun z => sq_nonneg _)
  have hsum := dens_sum_ae μ ν
  have hlam : lam.real Set.univ = 2 := by
    simp [lam, measureReal_def, ENNReal.toReal_add]; norm_num
  have bound : ∀ t : ℝ, 0 < t → |Δ| ≤ H / (4 * t) + t := by
    intro t ht
    rw [eΔ]
    calc |∫ z, (a z - b z) * d z ∂lam| ≤ ∫ z, |(a z - b z) * d z| ∂lam :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, ((Real.sqrt (a z) - Real.sqrt (b z)) ^ 2 / (4 * t) + t / 2) ∂lam := by
          refine integral_mono_ae (had.sub hbd |>.congr (ae_of_all _ fun z => by
              simp only [Pi.sub_apply]; ring)).abs
            ((hHint.div_const _).add (integrable_const _)) ?_
          filter_upwards [hsum] with z hz
          have := abs_sub_le_sq_div (ha0 z) (hb0 z) hz ht
          rw [abs_mul]
          have hd := hdb z
          have hab0 := abs_nonneg (a z - b z)
          calc |a z - b z| * |d z| ≤ |a z - b z| * (1 / 2) :=
                mul_le_mul_of_nonneg_left hd hab0
            _ ≤ _ := by
                have e2 : (Real.sqrt (a z) - Real.sqrt (b z)) ^ 2 / (4 * t) =
                    (Real.sqrt (a z) - Real.sqrt (b z)) ^ 2 / (2 * t) / 2 := by
                  field_simp; ring
                rw [e2]; linarith
      _ = H / (4 * t) + t := by
          rw [integral_add (hHint.div_const _) (integrable_const _), integral_div, integral_const,
            hlam]
          simp; ring
  have hΔ : Δ ^ 2 ≤ H := by
    rcases eq_or_ne Δ 0 with h0 | h0
    · rw [h0]; simpa using hH0
    · have hpos : 0 < |Δ| := abs_pos.2 h0
      have := bound (|Δ| / 2) (by positivity)
      have e3 : H / (4 * (|Δ| / 2)) = H / (2 * |Δ|) := by ring_nf
      rw [e3] at this
      have h4 : |Δ| / 2 ≤ H / (2 * |Δ|) := by linarith
      rw [le_div_iff₀ (by positivity)] at h4
      have := sq_abs Δ
      nlinarith
  rw [hellingerSq_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal hΔ

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

section Sec
variable {D Z : Type*} [MeasurableSpace D] [MeasurableSpace Z]

lemma secSet {ν : Measure D} [IsFiniteMeasure ν] {K N : Kernel D Z} [IsSFiniteKernel K]
    [IsSFiniteKernel N] {w : D × Z → ℝ≥0∞} (hw : Measurable w)
    (hK : ν ⊗ₘ K = (ν ⊗ₘ N).withDensity w) {S : Set (D × Z)} (hS : MeasurableSet S) :
    ∀ᵐ d ∂ν, K d (Prod.mk d ⁻¹' S) = ∫⁻ z in Prod.mk d ⁻¹' S, w (d, z) ∂(N d) := by
  have h1 : Measurable fun d => K d (Prod.mk d ⁻¹' S) := Kernel.measurable_kernel_prodMk_left hS
  have h2 : Measurable fun d => ∫⁻ z, S.indicator w (d, z) ∂(N d) :=
    (hw.indicator hS).lintegral_kernel_prod_right'
  have h3 : ∀ d, ∫⁻ z, S.indicator w (d, z) ∂(N d) =
      ∫⁻ z in Prod.mk d ⁻¹' S, w (d, z) ∂(N d) := by
    intro d
    rw [← lintegral_indicator (measurable_prodMk_left hS)]
    rfl
  have key : (fun d => K d (Prod.mk d ⁻¹' S)) =ᵐ[ν]
      (fun d => ∫⁻ z, S.indicator w (d, z) ∂(N d)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite h1 h2 (fun C hC _ => ?_)
    have hSC : MeasurableSet (S ∩ C ×ˢ Set.univ) := hS.inter (hC.prod MeasurableSet.univ)
    have eL : ∫⁻ d in C, K d (Prod.mk d ⁻¹' S) ∂ν = (ν ⊗ₘ K) (S ∩ C ×ˢ Set.univ) := by
      rw [Measure.compProd_apply hSC, ← lintegral_indicator hC]
      refine lintegral_congr (fun d => ?_)
      by_cases hd : d ∈ C
      · simp [Set.indicator_of_mem hd, Set.preimage_inter, Set.mk_preimage_prod_right hd]
      · simp [Set.indicator_of_notMem hd, Set.preimage_inter,
          Set.mk_preimage_prod_right_eq_empty hd]
    rw [eL, hK, withDensity_apply _ hSC, ← lintegral_indicator hSC,
      Measure.lintegral_compProd (hw.indicator hSC), ← lintegral_indicator hC]
    refine lintegral_congr (fun d => ?_)
    by_cases hd : d ∈ C
    · rw [Set.indicator_of_mem hd]
      refine lintegral_congr (fun z => ?_)
      by_cases hz : (d, z) ∈ S <;> simp [Set.indicator, hz, hd]
    · rw [Set.indicator_of_notMem hd]
      refine (lintegral_eq_zero_iff' (by fun_prop)).2 (Filter.Eventually.of_forall fun z => ?_)
      simp [Set.indicator, hd]
  filter_upwards [key] with d hd
  rw [hd, h3]

lemma lintegral_sec {Y : Type*} [MeasurableSpace Y] {ν : Measure D} [IsFiniteMeasure ν]
    {K N : Kernel D Z} [IsFiniteKernel K] [IsFiniteKernel N] {w : D × Z → ℝ≥0∞}
    (hw : Measurable w) (hK : ν ⊗ₘ K = (ν ⊗ₘ N).withDensity w)
    {μ : Measure (Y × D)} [IsFiniteMeasure μ] (hdom : μ.map Prod.snd ≤ ν)
    {F : (Y × D) × Z → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, ∫⁻ z, F (p, z) ∂(K p.2) ∂μ = ∫⁻ p, ∫⁻ z, F (p, z) * w (p.2, z) ∂(N p.2) ∂μ := by
  have hw' : Measurable (fun q : (Y × D) × Z => w (q.1.2, q.2)) :=
    hw.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      (μ ⊗ₘ Kernel.prodMkLeft Y K) (A ×ˢ B) =
        ((μ ⊗ₘ Kernel.prodMkLeft Y N).withDensity (fun q => w (q.1.2, q.2))) (A ×ˢ B) := by
    intro A B hA hB
    rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
      Measure.setLIntegral_compProd hw' hA hB]
    have hsec := secSet hw hK (MeasurableSet.univ.prod hB)
    have hsec' : ∀ᵐ d ∂ν, K d B = ∫⁻ z in B, w (d, z) ∂(N d) := by
      filter_upwards [hsec] with d hd
      rwa [Set.mk_preimage_prod_right (Set.mem_univ d)] at hd
    have hμ : ∀ᵐ p ∂μ, K p.2 B = ∫⁻ z in B, w (p.2, z) ∂(N p.2) :=
      ae_of_ae_map measurable_snd.aemeasurable (ae_mono hdom hsec')
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hμ] with p hp _
    simpa [Kernel.prodMkLeft_apply] using hp
  have hmeas : μ ⊗ₘ Kernel.prodMkLeft Y K =
      (μ ⊗ₘ Kernel.prodMkLeft Y N).withDensity (fun q => w (q.1.2, q.2)) := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect A B hA hB
    · rw [← Set.univ_prod_univ]
      exact hrect _ _ MeasurableSet.univ MeasurableSet.univ
  calc ∫⁻ p, ∫⁻ z, F (p, z) ∂(K p.2) ∂μ
      = ∫⁻ q, F q ∂(μ ⊗ₘ Kernel.prodMkLeft Y K) := by
        rw [Measure.lintegral_compProd hF]; rfl
    _ = ∫⁻ q, ((fun q : (Y × D) × Z => w (q.1.2, q.2)) * F) q
          ∂(μ ⊗ₘ Kernel.prodMkLeft Y N) := by
        rw [hmeas, lintegral_withDensity_eq_lintegral_mul _ hw' hF]
    _ = ∫⁻ p, ∫⁻ z, F (p, z) * w (p.2, z) ∂(N p.2) ∂μ := by
        rw [Measure.lintegral_compProd (hw'.mul hF)]
        simp only [Pi.mul_apply, Kernel.prodMkLeft_apply, mul_comm]

end Sec

section Conc
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma measurable_snoc_pair {X : Type*} [MeasurableSpace X] (t : ℕ) :
    Measurable (fun q : (Fin t → X) × X => Fin.snoc (α := fun _ => X) q.1 q.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  induction i using Fin.lastCases with
  | last => simpa using measurable_snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

lemma bind_univ_lt_top {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : Kernel Y D) [IsMarkovKernel κ] : μ.bind κ Set.univ < ∞ := by
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp [measure_lt_top]

instance isFiniteMeasure_histLaw (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsFiniteKernel K]
    (t : ℕ) : IsFiniteMeasure (histLaw alg K t) := by
  rw [histLaw_eq_seqMeasure]; exact isFiniteMeasure_seqMeasure _ t

/-- the dominating decision measure -/
noncomputable def nuD (alg : Algorithm D O) (N : Kernel D (ℝ × O)) (T : ℕ) : Measure D :=
  ∑ t ∈ Finset.range T, (histLaw alg N t).bind (alg.p t)

instance isFiniteMeasure_nuD (alg : Algorithm D O) (N : Kernel D (ℝ × O)) [IsFiniteKernel N]
    (T : ℕ) : IsFiniteMeasure (nuD alg N T) := by
  constructor
  rw [nuD, Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.2 (fun t _ => ?_)
  have := alg.markov t
  exact bind_univ_lt_top _ _

lemma bind_le_nuD (alg : Algorithm D O) (N : Kernel D (ℝ × O)) {T t : ℕ} (ht : t < T) :
    (histLaw alg N t).bind (alg.p t) ≤ nuD alg N T := by
  rw [Measure.le_iff]
  intro s hs
  rw [nuD, Measure.finsetSum_apply]
  exact Finset.single_le_sum (f := fun t => ((histLaw alg N t).bind (alg.p t)) s)
    (fun _ _ => bot_le) (Finset.mem_range.2 ht)

lemma map_snd_compProd_le (alg : Algorithm D O) (N : Kernel D (ℝ × O)) [IsFiniteKernel N]
    {T t : ℕ} (ht : t < T) :
    ((histLaw alg N t) ⊗ₘ (alg.p t)).map Prod.snd ≤ nuD alg N T := by
  have := alg.markov t
  have h := Measure.snd_compProd (histLaw alg N t) (alg.p t)
  rw [Measure.snd] at h
  rw [h]
  exact bind_le_nuD alg N ht

/-- the joint density `dM/dN` on decisions × outcomes -/
noncomputable def rfun (ν : Measure D) (M N : Kernel D (ℝ × O)) (x : D × ℝ × O) : ℝ :=
  min 1 (((ν ⊗ₘ M).rnDeriv (ν ⊗ₘ N)) x).toReal

lemma measurable_rfun (ν : Measure D) (M N : Kernel D (ℝ × O)) : Measurable (rfun ν M N) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma rfun_nonneg (ν : Measure D) (M N : Kernel D (ℝ × O)) (x) : 0 ≤ rfun ν M N x :=
  le_min zero_le_one ENNReal.toReal_nonneg

lemma rfun_le_one (ν : Measure D) (M N : Kernel D (ℝ × O)) (x) : rfun ν M N x ≤ 1 :=
  min_le_left _ _

lemma compProd_eq_M (ν : Measure D) [IsFiniteMeasure ν] (M Mhat : Kernel D (ℝ × O))
    [IsMarkovKernel M] [IsMarkovKernel Mhat] :
    ν ⊗ₘ M = (ν ⊗ₘ (M + Mhat)).withDensity (fun x => ENNReal.ofReal (rfun ν M (M + Mhat) x)) := by
  have hle : ν ⊗ₘ M ≤ ν ⊗ₘ (M + Mhat) := by
    rw [Measure.compProd_add_right]; exact Measure.le_add_right le_rfl
  have hac := Measure.absolutelyContinuous_of_le hle
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with x hx
  simp only [Pi.one_apply] at hx
  have hne : ((ν ⊗ₘ M).rnDeriv (ν ⊗ₘ (M + Mhat))) x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
  have h1 : (((ν ⊗ₘ M).rnDeriv (ν ⊗ₘ (M + Mhat))) x).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
  rw [rfun, min_eq_right h1, ENNReal.ofReal_toReal hne]

lemma compProd_eq_Mhat (ν : Measure D) [IsFiniteMeasure ν] (M Mhat : Kernel D (ℝ × O))
    [IsMarkovKernel M] [IsMarkovKernel Mhat] :
    ν ⊗ₘ Mhat =
      (ν ⊗ₘ (M + Mhat)).withDensity (fun x => ENNReal.ofReal (1 - rfun ν M (M + Mhat) x)) := by
  have hM := compProd_eq_M ν M Mhat
  have hr := measurable_rfun ν M (M + Mhat)
  ext s hs
  have hsum : (ν ⊗ₘ (M + Mhat)) s = (ν ⊗ₘ M) s + (ν ⊗ₘ Mhat) s := by
    rw [Measure.compProd_add_right, Measure.add_apply]
  have hone : (ν ⊗ₘ (M + Mhat)) s =
      ((ν ⊗ₘ (M + Mhat)).withDensity (fun x => ENNReal.ofReal (1 - rfun ν M (M + Mhat) x))) s
        + (ν ⊗ₘ M) s := by
    conv_rhs => rw [hM]
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_add_left (μ := (ν ⊗ₘ (M + Mhat)).restrict s)
        (f := fun a => ENNReal.ofReal (1 - rfun ν M (M + Mhat) a))
        (ENNReal.measurable_ofReal.comp (measurable_const.sub hr))]
    rw [← setLIntegral_one]
    refine lintegral_congr (fun x => ?_)
    rw [← ENNReal.ofReal_add (by linarith [rfun_le_one ν M (M + Mhat) x])
      (rfun_nonneg ν M (M + Mhat) x)]
    simp
  rw [hsum, add_comm] at hone
  exact (ENNReal.add_left_inj (measure_ne_top (ν ⊗ₘ M) s)).1 hone

/-- **factorization** of the history law of `K` against the history law of `N` -/
lemma lintegral_histLaw_factor (alg : Algorithm D O) {K N : Kernel D (ℝ × O)}
    [IsMarkovKernel K] [IsFiniteKernel N] (ν : Measure D) [IsFiniteMeasure ν] (T : ℕ)
    (hdomT : ∀ t < T, ((histLaw alg N t) ⊗ₘ (alg.p t)).map Prod.snd ≤ ν)
    {s : D × ℝ × O → ℝ} (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x)
    (hK : ν ⊗ₘ K = (ν ⊗ₘ N).withDensity (fun x => ENNReal.ofReal (s x))) :
    ∀ t ≤ T, ∀ f : (Fin t → D × ℝ × O) → ℝ≥0∞, Measurable f →
      ∫⁻ h, f h ∂(histLaw alg K t) =
        ∫⁻ h, f h * ENNReal.ofReal (∏ i, s (h i)) ∂(histLaw alg N t) := by
  have hdens : ∀ t, Measurable (fun h : Fin t → D × ℝ × O => ENNReal.ofReal (∏ i, s (h i))) :=
    fun t => ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ (fun i _ => hs.comp (measurable_pi_apply i)))
  have hw : Measurable (fun x => ENNReal.ofReal (s x)) := ENNReal.measurable_ofReal.comp hs
  intro t
  induction t with
  | zero =>
    intro _ f hf
    rw [histLaw_eq_seqMeasure, histLaw_eq_seqMeasure]
    show ∫⁻ h, f h ∂(Measure.dirac _) = ∫⁻ h, f h * _ ∂(Measure.dirac _)
    rw [lintegral_dirac' _ hf, lintegral_dirac' _
      (f := fun h => f h * ENNReal.ofReal (∏ i, s (h i))) (hf.mul (hdens 0))]
    simp
  | succ t ih =>
    intro ht f hf
    have hsn := measurable_snoc_pair (X := D × ℝ × O) t
    have hfs : Measurable (fun q : (Fin t → D × ℝ × O) × (D × ℝ × O) =>
        f (Fin.snoc (α := fun _ => D × ℝ × O) q.1 q.2)) := hf.comp hsn
    have hG : Measurable (fun H => ∫⁻ x, f (Fin.snoc (α := fun _ => D × ℝ × O) H x)
        ∂(algKernel alg K t H)) := hfs.lintegral_kernel_prod_right'
    have := alg.markov t
    -- the integrand on (histories × decisions) × outcomes
    set F : ((Fin t → D × ℝ × O) × D) × (ℝ × O) → ℝ≥0∞ := fun q =>
      f (Fin.snoc (α := fun _ => D × ℝ × O) q.1.1 (q.1.2, q.2)) *
        ENNReal.ofReal (∏ i, s (q.1.1 i)) with hFdef
    have hF : Measurable F := by
      refine (hf.comp (hsn.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
        ((hdens t).comp (measurable_fst.comp measurable_fst))
    have hFK : Measurable (fun q : (Fin t → D × ℝ × O) × D => ∫⁻ z, F (q, z) ∂(K q.2)) :=
      hF.lintegral_kernel_prod_right' (κ := K.comap Prod.snd measurable_snd)
    calc ∫⁻ h, f h ∂(histLaw alg K (t + 1))
        = ∫⁻ H, ∫⁻ x, f (Fin.snoc (α := fun _ => D × ℝ × O) H x) ∂(algKernel alg K t H)
            ∂(histLaw alg K t) := by
          rw [histLaw_eq_seqMeasure, lintegral_seqMeasure_succ _ _ hf, ← histLaw_eq_seqMeasure]
      _ = ∫⁻ H, (∫⁻ x, f (Fin.snoc (α := fun _ => D × ℝ × O) H x) ∂(algKernel alg K t H)) *
            ENNReal.ofReal (∏ i, s (H i)) ∂(histLaw alg N t) := ih (Nat.le_of_succ_le ht) _ hG
      _ = ∫⁻ q, ∫⁻ z, F (q, z) ∂(K q.2) ∂((histLaw alg N t) ⊗ₘ (alg.p t)) := by
          rw [Measure.lintegral_compProd hFK]
          refine lintegral_congr (fun H => ?_)
          have e : ∫⁻ x, f (Fin.snoc (α := fun _ => D × ℝ × O) H x) ∂(algKernel alg K t H) =
              ∫⁻ d, ∫⁻ z, f (Fin.snoc (α := fun _ => D × ℝ × O) H (d, z)) ∂(K d)
                ∂(alg.p t H) :=
            lintegral_algKernel alg K t H (hf.comp (hsn.comp measurable_prodMk_left))
          rw [e, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr (fun d => ?_)
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ q, ∫⁻ z, F (q, z) * ENNReal.ofReal (s (q.2, z)) ∂(N q.2)
            ∂((histLaw alg N t) ⊗ₘ (alg.p t)) :=
          lintegral_sec (w := fun x => ENNReal.ofReal (s x)) hw hK (hdomT t ht) hF
      _ = ∫⁻ h, f h * ENNReal.ofReal (∏ i, s (h i)) ∂(histLaw alg N (t + 1)) := by
          have hFw : Measurable (fun q : ((Fin t → D × ℝ × O) × D) × (ℝ × O) =>
              F q * ENNReal.ofReal (s (q.1.2, q.2))) :=
            hF.mul (hw.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          have hm : Measurable (fun q : (Fin t → D × ℝ × O) × D =>
              ∫⁻ z, F (q, z) * ENNReal.ofReal (s (q.2, z)) ∂(N q.2)) :=
            hFw.lintegral_kernel_prod_right' (κ := N.comap Prod.snd measurable_snd)
          rw [Measure.lintegral_compProd hm,
            histLaw_eq_seqMeasure alg N (t + 1),
            lintegral_seqMeasure_succ _ _
              (f := fun h => f h * ENNReal.ofReal (∏ i, s (h i))) (hf.mul (hdens _)),
            ← histLaw_eq_seqMeasure]
          refine lintegral_congr (fun H => ?_)
          have e : ∫⁻ x, f (Fin.snoc (α := fun _ => D × ℝ × O) H x) *
                ENNReal.ofReal (∏ i, s ((Fin.snoc (α := fun _ => D × ℝ × O) H x) i))
                ∂(algKernel alg N t H) =
              ∫⁻ d, ∫⁻ z, f (Fin.snoc (α := fun _ => D × ℝ × O) H (d, z)) *
                ENNReal.ofReal (∏ i, s ((Fin.snoc (α := fun _ => D × ℝ × O) H (d, z)) i))
                ∂(N d) ∂(alg.p t H) :=
            lintegral_algKernel alg N t H
              ((hf.mul (hdens _)).comp (hsn.comp measurable_prodMk_left))
          rw [e]
          refine lintegral_congr (fun d => lintegral_congr (fun z => ?_))
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hs0 _), hFdef]
          ring

end Conc

section Main
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma withDensity_eq_of_lintegral {T' : ℕ} (μ ν : Measure (Fin T' → D × ℝ × O)) (g : (Fin T' → D × ℝ × O) → ℝ≥0∞)
    (_hg : Measurable g)
    (h : ∀ f, Measurable f → ∫⁻ x, f x ∂μ = ∫⁻ x, f x * g x ∂ν) : μ = ν.withDensity g := by
  ext A hA
  rw [withDensity_apply _ hA, ← lintegral_indicator_one hA,
    h _ (measurable_one.indicator hA), ← lintegral_indicator hA]
  refine lintegral_congr (fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

/-- Change of measure between history laws, log-free: if the averaged squared Hellinger
distance between `M` and `Mhat` is at most `δ / T`, then every event's probability under
`Mhat` exceeds its probability under `M` by at most `5 δ^{1/4} + 2 δ`. -/
theorem histLaw_le_add (alg : Algorithm D O) (M Mhat : Kernel D (ℝ × O))
    [IsMarkovKernel M] [IsMarkovKernel Mhat] (T : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hD : (T : ℝ≥0∞) * ∫⁻ d, hellingerSq (M d) (Mhat d) ∂(avgActionDist alg Mhat T)
      ≤ ENNReal.ofReal δ)
    {A : Set (Fin T → D × ℝ × O)} (hA : MeasurableSet A) :
    (histLaw alg Mhat T A).toReal ≤ (histLaw alg M T A).toReal + 5 * δ ^ ((1 : ℝ) / 4) + 2 * δ := by
  classical
  set N : Kernel D (ℝ × O) := M + Mhat with hN
  set ν : Measure D := nuD alg N T with hν
  set r : D × ℝ × O → ℝ := rfun ν M N with hrdef
  have hr : Measurable r := measurable_rfun ν M N
  have hr0 : ∀ x, 0 ≤ r x := rfun_nonneg ν M N
  have hr1 : ∀ x, r x ≤ 1 := rfun_le_one ν M N
  have hr' : Measurable (fun x => 1 - r x) := measurable_const.sub hr
  have hdomT : ∀ t < T, ((histLaw alg N t) ⊗ₘ (alg.p t)).map Prod.snd ≤ ν :=
    fun t ht => map_snd_compProd_le alg N ht
  have hMeq : ν ⊗ₘ M = (ν ⊗ₘ N).withDensity (fun x => ENNReal.ofReal (r x)) :=
    compProd_eq_M ν M Mhat
  have hMheq : ν ⊗ₘ Mhat = (ν ⊗ₘ N).withDensity (fun x => ENNReal.ofReal (1 - r x)) :=
    compProd_eq_Mhat ν M Mhat
  have facM := lintegral_histLaw_factor alg (K := M) (N := N) ν T hdomT hr hr0 hMeq
  have facMh := lintegral_histLaw_factor alg (K := Mhat) (N := N) ν T hdomT hr'
    (fun x => by linarith [hr1 x]) hMheq
  have hdens : ∀ t, Measurable (fun h : Fin t → D × ℝ × O => ENNReal.ofReal (∏ i, r (h i))) :=
    fun t => ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ (fun i _ => hr.comp (measurable_pi_apply i)))
  have hdens' : ∀ t, Measurable
      (fun h : Fin t → D × ℝ × O => ENNReal.ofReal (∏ i, (1 - r (h i)))) :=
    fun t => ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ (fun i _ => hr'.comp (measurable_pi_apply i)))
  have eqM : histLaw alg M T =
      (seqMeasure (algKernel alg N) T).withDensity (fun h => ENNReal.ofReal (∏ i, r (h i))) := by
    rw [← histLaw_eq_seqMeasure]
    exact withDensity_eq_of_lintegral _ _ _ (hdens T) (fun f hf => facM T le_rfl f hf)
  have eqMh : histLaw alg Mhat T =
      (seqMeasure (algKernel alg N) T).withDensity
        (fun h => ENNReal.ofReal (∏ i, (1 - r (h i)))) := by
    rw [← histLaw_eq_seqMeasure]
    exact withDensity_eq_of_lintegral _ _ _ (hdens' T) (fun f hf => facMh T le_rfl f hf)
  -- sections
  have hw : Measurable (fun x => ENNReal.ofReal (r x)) := ENNReal.measurable_ofReal.comp hr
  have hw' : Measurable (fun x => ENNReal.ofReal (1 - r x)) := ENNReal.measurable_ofReal.comp hr'
  have hsecM : ∀ S, MeasurableSet S → ∀ᵐ d ∂ν, M d (Prod.mk d ⁻¹' S) =
      ∫⁻ z in Prod.mk d ⁻¹' S, ENNReal.ofReal (r (d, z)) ∂(N d) :=
    fun S hS => secSet hw hMeq hS
  have hsecMh : ∀ S, MeasurableSet S → ∀ᵐ d ∂ν, Mhat d (Prod.mk d ⁻¹' S) =
      ∫⁻ z in Prod.mk d ⁻¹' S, ENNReal.ofReal (1 - r (d, z)) ∂(N d) :=
    fun S hS => secSet hw' hMheq hS
  -- the one-round hypotheses
  have hκ : ∀ t < T, ∀ᵐ H ∂(seqMeasure (algKernel alg N) t),
      ∫⁻ x, ENNReal.ofReal (r x) ∂(algKernel alg N t H) = 1 ∧
        ∫⁻ x, ENNReal.ofReal (1 - r x) ∂(algKernel alg N t H) = 1 := by
    intro t ht
    have := alg.markov t
    rw [← histLaw_eq_seqMeasure]
    have h1 := hsecM Set.univ MeasurableSet.univ
    have h2 := hsecMh Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ, measure_univ] at h1 h2
    have h12 : ∀ᵐ q ∂((histLaw alg N t) ⊗ₘ (alg.p t)),
        (1 = ∫⁻ z, ENNReal.ofReal (r (q.2, z)) ∂(N q.2)) ∧
          (1 = ∫⁻ z, ENNReal.ofReal (1 - r (q.2, z)) ∂(N q.2)) :=
      ae_of_ae_map measurable_snd.aemeasurable (ae_mono (hdomT t ht) (h1.and h2))
    filter_upwards [Measure.ae_ae_of_ae_compProd h12] with H hH
    have e1 : ∫⁻ x, ENNReal.ofReal (r x) ∂(algKernel alg N t H) =
        ∫⁻ d, ∫⁻ z, ENNReal.ofReal (r (d, z)) ∂(N d) ∂(alg.p t H) :=
      lintegral_algKernel alg N t H hw
    have e2 : ∫⁻ x, ENNReal.ofReal (1 - r x) ∂(algKernel alg N t H) =
        ∫⁻ d, ∫⁻ z, ENNReal.ofReal (1 - r (d, z)) ∂(N d) ∂(alg.p t H) :=
      lintegral_algKernel alg N t H hw'
    rw [e1, e2]
    constructor
    · rw [lintegral_congr_ae (hH.mono fun d hd => hd.1.symm)]; simp
    · rw [lintegral_congr_ae (hH.mono fun d hd => hd.2.symm)]; simp
  -- affinity defect
  set β : D → ℝ≥0∞ := fun d => ∫⁻ z, ENNReal.ofReal (Real.sqrt (r (d, z) * (1 - r (d, z))))
    ∂(N d) with hβ
  have hgm : Measurable (fun x : D × ℝ × O => ENNReal.ofReal (Real.sqrt (r x * (1 - r x)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (hr.mul hr'))
  have hβm : Measurable β := hgm.lintegral_kernel_prod_right'
  have hβ1 : Measurable (fun d => 1 - β d) := measurable_const.sub hβm
  have haff : ∀ᵐ d ∂ν, 1 - β d ≤ hellingerSq (M d) (Mhat d) / 2 := by
    have hall : ∀ᵐ d ∂ν, ∀ a b : ℚ,
        (M d (Prod.mk d ⁻¹' (r ⁻¹' Set.Ico (a : ℝ) b)) =
            ∫⁻ z in Prod.mk d ⁻¹' (r ⁻¹' Set.Ico (a : ℝ) b), ENNReal.ofReal (r (d, z)) ∂(N d) ∧
          Mhat d (Prod.mk d ⁻¹' (r ⁻¹' Set.Ico (a : ℝ) b)) =
            ∫⁻ z in Prod.mk d ⁻¹' (r ⁻¹' Set.Ico (a : ℝ) b), ENNReal.ofReal (1 - r (d, z))
              ∂(N d)) ∧
        (M d (Prod.mk d ⁻¹' (r ⁻¹' Set.Icc (a : ℝ) b)) =
            ∫⁻ z in Prod.mk d ⁻¹' (r ⁻¹' Set.Icc (a : ℝ) b), ENNReal.ofReal (r (d, z)) ∂(N d) ∧
          Mhat d (Prod.mk d ⁻¹' (r ⁻¹' Set.Icc (a : ℝ) b)) =
            ∫⁻ z in Prod.mk d ⁻¹' (r ⁻¹' Set.Icc (a : ℝ) b), ENNReal.ofReal (1 - r (d, z))
              ∂(N d)) := by
      refine ae_all_iff.2 (fun a => ae_all_iff.2 (fun b => ?_))
      have m1 : MeasurableSet (r ⁻¹' Set.Ico (a : ℝ) b) := hr measurableSet_Ico
      have m2 : MeasurableSet (r ⁻¹' Set.Icc (a : ℝ) b) := hr measurableSet_Icc
      filter_upwards [hsecM _ m1, hsecMh _ m1, hsecM _ m2, hsecMh _ m2] with d e1 e2 e3 e4
      exact ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
    filter_upwards [hall] with d hd
    have hNd : N d = M d + Mhat d := rfl
    have := one_sub_affinity_le (M d) (Mhat d) (fun z => r (d, z))
      (hr.comp measurable_prodMk_left) (fun z => hr0 _) (fun z => hr1 _)
      (fun a b => by rw [← hNd]; exact hd a b)
    rw [hβ]
    simp only
    rw [hNd]
    exact this
  -- average action distribution is dominated by ν
  have hle_hist : ∀ t < T, histLaw alg Mhat t ≤ histLaw alg N t := by
    intro t ht
    rw [Measure.le_iff]
    intro B hB
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB,
      facMh t ht.le _ (measurable_one.indicator hB)]
    refine lintegral_mono (fun h => ?_)
    have hp : ENNReal.ofReal (∏ i, (1 - r (h i))) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      exact Finset.prod_le_one (fun i _ => by linarith [hr1 (h i)])
        (fun i _ => by linarith [hr0 (h i)])
    calc B.indicator 1 h * ENNReal.ofReal (∏ i, (1 - r (h i))) ≤ B.indicator 1 h * 1 :=
          mul_le_mul_right hp _
      _ = B.indicator 1 h := mul_one _
  have havg : avgActionDist alg Mhat T ≤ ν := by
    refine (avgActionDist_le alg Mhat T).trans ?_
    rw [Measure.le_iff]
    intro B hB
    rw [Measure.finsetSum_apply, hν, nuD, Measure.finsetSum_apply, Finset.sum_range]
    refine Finset.sum_le_sum (fun t _ => ?_)
    have := alg.markov t
    rw [Measure.bind_apply hB (alg.p t).aemeasurable, Measure.bind_apply hB (alg.p t).aemeasurable]
    exact lintegral_mono' (hle_hist t t.isLt) le_rfl
  have haff' : ∀ᵐ d ∂(avgActionDist alg Mhat T), 1 - β d ≤ hellingerSq (M d) (Mhat d) / 2 :=
    ae_mono havg haff
  -- the defect bound
  have hdelta : ∑ t ∈ Finset.range T, ∫⁻ H, ENNReal.ofReal (∏ i, (1 - r (H i))) *
        (1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(algKernel alg N t H))
          ∂(seqMeasure (algKernel alg N) t) ≤ ENNReal.ofReal (δ / 2) := by
    rw [Finset.sum_range]
    calc ∑ t : Fin T, ∫⁻ H, ENNReal.ofReal (∏ i, (1 - r (H i))) *
          (1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(algKernel alg N t H))
            ∂(seqMeasure (algKernel alg N) t)
        ≤ ∑ t : Fin T, ∫⁻ H, ∫⁻ d, (1 - β d) ∂(alg.p t H) ∂(histLaw alg Mhat t) := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          have := alg.markov t
          have hmeasF : Measurable (fun H : Fin t → D × ℝ × O =>
              1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(algKernel alg N t H)) :=
            measurable_const.sub (hgm.lintegral_kernel)
          rw [← histLaw_eq_seqMeasure,
            show (∫⁻ H, ENNReal.ofReal (∏ i, (1 - r (H i))) *
              (1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(algKernel alg N t H))
                ∂(histLaw alg N t)) =
              ∫⁻ H, (1 - ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x)))
                ∂(algKernel alg N t H)) * ENNReal.ofReal (∏ i, (1 - r (H i)))
                  ∂(histLaw alg N t) from lintegral_congr (fun H => mul_comm _ _),
            ← facMh t t.isLt.le _ hmeasF]
          refine lintegral_mono (fun H => ?_)
          have e : ∫⁻ x, ENNReal.ofReal (Real.sqrt (r x * (1 - r x))) ∂(algKernel alg N t H) =
              ∫⁻ d, β d ∂(alg.p t H) := lintegral_algKernel alg N t H hgm
          rw [e, tsub_le_iff_right]
          calc (1 : ℝ≥0∞) = ∫⁻ _d, 1 ∂(alg.p t H) := by simp
            _ ≤ ∫⁻ d, ((1 - β d) + β d) ∂(alg.p t H) := lintegral_mono (fun d => le_tsub_add)
            _ = ∫⁻ d, (1 - β d) ∂(alg.p t H) + ∫⁻ d, β d ∂(alg.p t H) :=
              lintegral_add_left hβ1 _
      _ = (T : ℝ≥0∞) * ∫⁻ d, (1 - β d) ∂(avgActionDist alg Mhat T) :=
          (lintegral_avgActionDist alg Mhat T hβ1).symm
      _ ≤ (T : ℝ≥0∞) * ((∫⁻ d, hellingerSq (M d) (Mhat d) ∂(avgActionDist alg Mhat T)) * 2⁻¹) := by
          gcongr
          rw [← lintegral_mul_const' _ _ (by simp)]
          refine lintegral_mono_ae (haff'.mono fun d hd => ?_)
          rwa [← div_eq_mul_inv]
      _ = ((T : ℝ≥0∞) * ∫⁻ d, hellingerSq (M d) (Mhat d) ∂(avgActionDist alg Mhat T)) * 2⁻¹ := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal δ * 2⁻¹ := by gcongr
      _ = ENNReal.ofReal (δ / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv]; simp
  have key := seq_density_tv (algKernel alg N) r hr hr0 hr1 T hκ (δ / 2) (by positivity)
    hdelta hA
  rw [← eqM, ← eqMh] at key
  have hpow : (δ / 2) ^ ((1 : ℝ) / 4) ≤ δ ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h1 := neg_abs_le ((histLaw alg M T A).toReal - (histLaw alg Mhat T A).toReal)
  linarith

end Main

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]; exact h x))

lemma measurable_gap (K : Kernel D (ℝ × O)) : Measurable (gap K) := by
  unfold gap
  exact measurable_const.sub (measurable_meanReward K)

lemma gap_mem (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    0 ≤ gap K d ∧ gap K d ≤ 1 := by
  have : Nonempty D := ⟨d⟩
  have h1 := meanReward_mem K hK d
  have h2 := optValue_mem K hK
  have h3 := meanReward_le_optValue K hK d
  unfold gap
  constructor <;> linarith

lemma constrainedDECRef_le (ε : ℝ) (S : Set (Kernel D (ℝ × O))) (hS : ∀ M ∈ S, IsModel M)
    (Mhat : Kernel D (ℝ × O)) (p : ProbabilityMeasure D) :
    constrainedDECRef ε S Mhat ≤ sSup ((fun M => ∫ d, gap M d ∂(p : Measure D)) ''
      {M | M ∈ S ∧ ∫⁻ d, hellingerSq (M d) (Mhat d) ∂(p : Measure D) ≤ ENNReal.ofReal (ε ^ 2)}) := by
  unfold constrainedDECRef
  refine ciInf_le ⟨0, ?_⟩ p
  rintro _ ⟨q, rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨M, hM, rfl⟩
  exact integral_nonneg (fun d => (gap_mem M (hS M hM.1) d).1)

lemma sq_integral_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have hi1 : Integrable (fun x => |f x|) μ :=
    integrable_of_bdd μ hf.abs C (fun x => by rw [abs_abs]; exact hC x)
  have hi2 : Integrable (fun x => f x ^ 2) μ := by
    refine integrable_of_bdd μ (hf.pow_const 2) (C ^ 2) (fun x => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  set m := ∫ x, |f x| ∂μ
  have h0 : 0 ≤ ∫ x, (|f x| - m) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hexp : ∫ x, (|f x| - m) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - m ^ 2 := by
    have : (fun x => (|f x| - m) ^ 2) = fun x => f x ^ 2 - 2 * m * |f x| + m ^ 2 := by
      funext x; rw [sub_sq, sq_abs]; ring
    rw [this, integral_add (f := fun x => f x ^ 2 - 2 * m * |f x|) (g := fun _ => m ^ 2)
      (hi2.sub (hi1.const_mul _)) (integrable_const _),
      integral_sub (f := fun x => f x ^ 2) (g := fun x => 2 * m * |f x|) hi2 (hi1.const_mul _),
      integral_const_mul, integral_const]
    simp [m]; ring
  linarith

lemma hellingerSq_self' {α : Type*} [MeasurableSpace α] (μ : Measure α) : hellingerSq μ μ = 0 := by
  simp [hellingerSq]

lemma lintegral_ofReal_eq_polGap (alg : Algorithm D O) {φ : D → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ d, 0 ≤ φ d) (hφ1 : ∀ d, φ d ≤ 1) (t : ℕ) (H : Fin t → D × ℝ × O) :
    ∫⁻ d, ENNReal.ofReal (φ d) ∂(alg.p t H) = ENNReal.ofReal (polGap alg φ t H) := by
  have := alg.markov t
  rw [polGap, ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd _ hφ 1 (fun d => by
    rw [abs_of_nonneg (hφ0 d)]; exact hφ1 d)) (Filter.Eventually.of_forall hφ0)]

/-- decomposition of integrals against the stopped algorithm's average action distribution -/
lemma stop_avg_eq (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g) (hg0 : ∀ d, 0 ≤ g d)
    (L : ℝ) (π0 : D) (K : Kernel D (ℝ × O)) [IsMarkovKernel K] (T : ℕ)
    {φ : D → ℝ} (hφ : Measurable φ) (hφ0 : ∀ d, 0 ≤ φ d) (hφ1 : ∀ d, φ d ≤ 1) :
    (T : ℝ≥0∞) * ∫⁻ d, ENNReal.ofReal (φ d) ∂(avgActionDist (stopAlg alg g hg hg0 L π0) K T) =
      ∫⁻ h, ENNReal.ofReal (∑ t : Fin T, stopWeight alg g L t (res t t.isLt.le h) *
          polGap alg φ t (res t t.isLt.le h)) ∂(histLaw (stopAlg alg g hg hg0 L π0) K T) +
        ∑ t : Fin T, ∫⁻ H, ENNReal.ofReal (1 - stopWeight alg g L t H) * ENNReal.ofReal (φ π0)
          ∂(histLaw (stopAlg alg g hg hg0 L π0) K t) := by
  set alg' := stopAlg alg g hg hg0 L π0
  rw [lintegral_avgActionDist alg' K T (φ := fun d => ENNReal.ofReal (φ d)) hφ.ennreal_ofReal]
  have hw := fun t H => stopWeight_mem alg hg0 L t H
  have hmeasW := measurable_stopWeight alg hg L
  have hmeasP := measurable_polGap alg hφ
  have h1 : ∀ t : Fin T, ∫⁻ H, ∫⁻ d, ENNReal.ofReal (φ d) ∂(alg'.p t H) ∂(histLaw alg' K t) =
      ∫⁻ H, ENNReal.ofReal (stopWeight alg g L t H * polGap alg φ t H) ∂(histLaw alg' K t) +
      ∫⁻ H, ENNReal.ofReal (1 - stopWeight alg g L t H) * ENNReal.ofReal (φ π0)
        ∂(histLaw alg' K t) := by
    intro t
    rw [← lintegral_add_left (f := fun H => ENNReal.ofReal (stopWeight alg g L t H * polGap alg φ t H))
      (ENNReal.measurable_ofReal.comp ((hmeasW t).mul (hmeasP t)))]
    congr 1; funext H
    rw [lintegral_stopAlg_p _ _ _ _ _ _ _ _ _ hφ.ennreal_ofReal, lintegral_ofReal_eq_polGap alg hφ hφ0 hφ1,
      ENNReal.ofReal_mul (hw t H).1]
  rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_add_distrib]
  congr 1
  rw [← lintegral_histLaw_sum_res alg' K T
    (fun t H => ENNReal.ofReal (stopWeight alg g L t H * polGap alg φ t H))
    (fun t => ENNReal.measurable_ofReal.comp ((hmeasW t).mul (hmeasP t)))]
  congr 1; funext h
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro t _
  exact mul_nonneg (hw _ _).1 (integral_nonneg (fun d => hφ0 d))

/-- the stopped regret functional under the stopped algorithm is at most the regret of the
original algorithm -/
lemma lintegral_stop_le_expRegret (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) (M : Kernel D (ℝ × O)) (hM : IsModel M) (T : ℕ) :
    ∫⁻ h, ENNReal.ofReal (∑ t : Fin T, stopWeight alg g L t (res t t.isLt.le h) *
          polGap alg (gap M) t (res t t.isLt.le h)) ∂(histLaw (stopAlg alg g hg hg0 L π0) M T)
      ≤ ENNReal.ofReal (expRegret alg M T) := by
  have : IsMarkovKernel M := hM.1
  set alg' := stopAlg alg g hg hg0 L π0
  have hw := fun t H => stopWeight_mem alg hg0 L t H
  have hmeasW := measurable_stopWeight alg hg L
  have hmeasP := measurable_polGap alg (measurable_gap M)
  have hgm := fun d => gap_mem M hM d
  have hpol := lintegral_ofReal_eq_polGap alg (measurable_gap M) (fun d => (hgm d).1)
    (fun d => (hgm d).2)
  rw [expRegret_eq alg M hM T, ENNReal.ofReal_toReal]
  · calc _ = ∑ t : Fin T, ∫⁻ H, ENNReal.ofReal (stopWeight alg g L t H) *
            ENNReal.ofReal (polGap alg (gap M) t H) ∂(histLaw alg' M t) := by
          rw [← lintegral_histLaw_sum_res alg' M T (fun t H => ENNReal.ofReal (stopWeight alg g L t H)
            * ENNReal.ofReal (polGap alg (gap M) t H)) (fun t => (ENNReal.measurable_ofReal.comp
              (hmeasW t)).mul (ENNReal.measurable_ofReal.comp (hmeasP t)))]
          congr 1; funext h
          rw [ENNReal.ofReal_sum_of_nonneg]
          · congr 1; funext t; rw [ENNReal.ofReal_mul (hw _ _).1]
          · intro t _
            exact mul_nonneg (hw _ _).1 (integral_nonneg (fun d => (hgm d).1))
      _ = ∑ t : Fin T, ∫⁻ H, ENNReal.ofReal (stopWeight alg g L t H) *
            ENNReal.ofReal (polGap alg (gap M) t H) ∂(histLaw alg M t) := by
          congr 1; funext t
          exact (lintegral_stopWeight_mul_histLaw alg g hg hg0 L π0 M t
            (ENNReal.measurable_ofReal.comp (hmeasP t))).symm
      _ ≤ ∑ t : Fin T, ∫⁻ H, ∫⁻ d, ENNReal.ofReal (gap M d) ∂(alg.p t H) ∂(histLaw alg M t) := by
          gcongr with t _ H
          rw [hpol]
          calc _ ≤ 1 * ENNReal.ofReal (polGap alg (gap M) t H) := by
                gcongr; exact ENNReal.ofReal_le_one.2 (hw _ _).2
            _ = _ := one_mul _
  · refine ne_top_of_le_ne_top (b := ∑ _t : Fin T, (1 : ℝ≥0∞)) (by simp) ?_
    gcongr with t _
    calc _ ≤ ∫⁻ _H, (1 : ℝ≥0∞) ∂(histLaw alg M t) := by
          refine lintegral_mono (fun H => ?_)
          rw [hpol]; exact ENNReal.ofReal_le_one.2 (by
            have := alg.markov t
            calc polGap alg (gap M) t H ≤ ∫ _d, (1:ℝ) ∂(alg.p t H) :=
                  integral_mono (integrable_of_bdd _ (measurable_gap M) 1 (fun d => by
                    rw [abs_of_nonneg (hgm d).1]; exact (hgm d).2)) (integrable_const _)
                    (fun d => (hgm d).2)
              _ = 1 := by simp)
      _ = 1 := by simp

/-- pathwise lower bound for the stopped regret functional -/
lemma pathwise_bound (alg : Algorithm D O) (M Mhat : Kernel D (ℝ × O)) (hM : IsModel M)
    (hMhat : IsModel Mhat) {L : ℝ} (hL : 0 ≤ L) {T : ℕ} (h : Fin T → D × ℝ × O) {m : ℝ}
    (hΓ0 : 0 ≤ optValue M - optValue Mhat) (hmΓ : m ≤ optValue M - optValue Mhat)
    (hmL : m * T ≤ L) :
    m * T - ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
        polGap alg (fun d => |meanReward M d - meanReward Mhat d|) t (res t t.isLt.le h)
      ≤ ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
        polGap alg (gap M) t (res t t.isLt.le h) := by
  set Γ := optValue M - optValue Mhat with hΓdef
  have hg0 : ∀ d, 0 ≤ gap Mhat d := fun d => (gap_mem Mhat hMhat d).1
  have hw := fun (t : ℕ) H => stopWeight_mem alg hg0 L t H
  have hmM := measurable_meanReward M
  have hmMh := measurable_meanReward Mhat
  -- per-round inequality
  have hround : ∀ (t : ℕ) (H : Fin t → D × ℝ × O),
      Γ + polGap alg (gap Mhat) t H - polGap alg (fun d => |meanReward M d - meanReward Mhat d|) t H
        ≤ polGap alg (gap M) t H := by
    intro t H
    have := alg.markov t
    have i1 : Integrable (gap Mhat) (alg.p t H) := integrable_of_bdd _ (measurable_gap Mhat) 1
      (fun d => by rw [abs_of_nonneg (gap_mem Mhat hMhat d).1]; exact (gap_mem Mhat hMhat d).2)
    have i2 : Integrable (fun d => |meanReward M d - meanReward Mhat d|) (alg.p t H) :=
      integrable_of_bdd _ (hmM.sub hmMh).abs 1 (fun d => by
        rw [abs_abs]
        have a := meanReward_mem M hM d; have b := meanReward_mem Mhat hMhat d
        rw [abs_le]; constructor <;> linarith)
    have i3 : Integrable (gap M) (alg.p t H) := integrable_of_bdd _ (measurable_gap M) 1
      (fun d => by rw [abs_of_nonneg (gap_mem M hM d).1]; exact (gap_mem M hM d).2)
    have e1 : ∫ d, (Γ + (gap Mhat d - |meanReward M d - meanReward Mhat d|)) ∂(alg.p t H) =
        Γ + (polGap alg (gap Mhat) t H -
          polGap alg (fun d => |meanReward M d - meanReward Mhat d|) t H) := by
      rw [integral_add (f := fun _ => Γ) (g := fun d => gap Mhat d - |meanReward M d - meanReward Mhat d|)
        (integrable_const Γ) (i1.sub i2),
        integral_sub (f := gap Mhat) (g := fun d => |meanReward M d - meanReward Mhat d|) i1 i2]
      simp [polGap]
    have e2 : ∫ d, (Γ + (gap Mhat d - |meanReward M d - meanReward Mhat d|)) ∂(alg.p t H) ≤
        polGap alg (gap M) t H := by
      refine integral_mono ((integrable_const Γ).add (i1.sub i2)) i3 (fun d => ?_)
      have := le_abs_self (meanReward M d - meanReward Mhat d)
      show Γ + (gap Mhat d - |meanReward M d - meanReward Mhat d|) ≤ gap M d
      rw [hΓdef]; unfold gap; linarith
    linarith
  have hsum : Γ * ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) +
      ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
        polGap alg (gap Mhat) t (res t t.isLt.le h) -
      ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
        polGap alg (fun d => |meanReward M d - meanReward Mhat d|) t (res t t.isLt.le h)
      ≤ ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
        polGap alg (gap M) t (res t t.isLt.le h) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun t _ => ?_)
    have := hround t (res t t.isLt.le h)
    have w0 := (hw t (res t t.isLt.le h)).1
    nlinarith
  rcases stopWeight_dichotomy alg hg0 hL h with hall | hL'
  · have hs : ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) = T := by
      simp [hall]
    have hpos : 0 ≤ ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
        polGap alg (gap Mhat) t (res t t.isLt.le h) :=
      Finset.sum_nonneg (fun t _ => mul_nonneg (hw _ _).1 (integral_nonneg (fun d => hg0 d)))
    rw [hs] at hsum
    nlinarith
  · have hpos : 0 ≤ ∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) :=
      Finset.sum_nonneg (fun t _ => (hw _ _).1)
    rw [hL'] at hsum
    nlinarith

lemma ofReal_mul_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {φ : α → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (T : ℕ) :
    (T : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal (T * ∫ x, φ x ∂μ) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast,
    ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd μ hφ 1 (fun x => by
      rw [abs_of_nonneg (hφ0 x)]; exact hφ1 x)) (Filter.Eventually.of_forall hφ0)]

lemma rpow_quarter_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 10 ^ 8) :
    (c ^ 2) ^ ((1 : ℝ) / 4) ≤ 1 / 10 ^ 4 := by
  have h1 : c ^ 2 ≤ ((1 : ℝ) / 10 ^ 4) ^ 4 := by
    have : c ^ 2 ≤ (1 / 10 ^ 8) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    calc c ^ 2 ≤ (1 / 10 ^ 8) ^ 2 := this
      _ = ((1 : ℝ) / 10 ^ 4) ^ 4 := by norm_num
  calc (c ^ 2) ^ ((1 : ℝ) / 4) ≤ (((1 : ℝ) / 10 ^ 4) ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (sq_nonneg c) h1 (by norm_num)
    _ = 1 / 10 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma final_arith (Δs Δ T R : ℝ) (h1 : 19 / 20 * Δs < Δ) (hT : 0 < T) (h0 : 0 ≤ Δs)
    (h2 : Δ / 5 * T * (37 / 100) ≤ R) : 1 / 20 * Δs * T ≤ R := by
  nlinarith [mul_lt_mul_of_pos_right h1 hT, mul_nonneg h0 hT.le]

set_option maxHeartbeats 1000000 in
/-- The core lower bound with explicit constants `c ≤ 10⁻⁸`, `C = 1/20`. -/
theorem core_lower_bound (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 10 ^ 8)
    (Ms : Set (Kernel D (ℝ × O))) (hMs : ∀ M ∈ Ms, IsModel M) (T : ℕ) (hT : 1 ≤ T)
    (hdec : 10 * (c / Real.sqrt T) ≤ constrainedDEC (c / Real.sqrt T) Ms) (alg : Algorithm D O) :
    ∃ M ∈ Ms, (1 / 20) * constrainedDEC (c / Real.sqrt T) Ms * T ≤ expRegret alg M T := by
  set ε := c / Real.sqrt T with hε
  set Δs := constrainedDEC ε Ms with hΔs
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hεpos : 0 < ε := div_pos hc0 (Real.sqrt_pos.2 hTpos)
  have hTε : (T : ℝ) * ε ^ 2 = c ^ 2 := by
    rw [hε, div_pow, Real.sq_sqrt hTpos.le]; field_simp
  have hΔspos : 0 < Δs := by linarith
  have hDne : Nonempty D := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := alg.markov 0
    have h1 := measure_univ (μ := alg.p 0 isEmptyElim)
    rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
    exact zero_ne_one h1
  -- choose the reference model
  obtain ⟨_, ⟨Mhat, hMhat, rfl⟩, hlt⟩ : ∃ x ∈ (fun Mh => constrainedDECRef ε (insert Mh Ms) Mh) ''
      kernelHull Ms, (19 / 20 : ℝ) * Δs < x := by
    apply exists_lt_of_lt_csSup
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have : Δs = 0 := by rw [hΔs, constrainedDEC, hne, Real.sSup_empty]
      linarith
    · change (19 / 20 : ℝ) * Δs < constrainedDEC ε Ms
      linarith
  set Δ := constrainedDECRef ε (insert Mhat Ms) Mhat with hΔ
  have hMhatM : IsModel Mhat := isModel_of_mem_kernelHull Ms hMs hMhat
  have : IsMarkovKernel Mhat := hMhatM.1
  have hΔpos : 0 < Δ := by linarith
  have hεΔ : 19 * ε / 2 < Δ := by linarith
  set η := Δ / 100 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨π0, hπ0⟩ := exists_meanReward_gt Mhat hMhatM hηpos
  have hgπ0 : gap Mhat π0 ≤ η := by unfold gap; linarith
  have hg := measurable_gap Mhat
  have hg0 : ∀ d, 0 ≤ gap Mhat d := fun d => (gap_mem Mhat hMhatM d).1
  have hg1 : ∀ d, gap Mhat d ≤ 1 := fun d => (gap_mem Mhat hMhatM d).2
  set L := Δ / 2 * T with hL
  have hL0 : 0 ≤ L := by positivity
  set alg' := stopAlg alg (gap Mhat) hg hg0 L π0 with halg'
  have hP : IsProbabilityMeasure (avgActionDist alg' Mhat T) :=
    isProbabilityMeasure_avgActionDist _ _ hT
  set pbar := avgActionDist alg' Mhat T with hpbar
  let P : ProbabilityMeasure D := ⟨pbar, hP⟩
  have hinsert : ∀ M ∈ insert Mhat Ms, IsModel M := by
    intro M hM
    rcases hM with rfl | hM
    · exact hMhatM
    · exact hMs M hM
  have hle := constrainedDECRef_le ε (insert Mhat Ms) hinsert Mhat P
  change Δ ≤ sSup ((fun M => ∫ d, gap M d ∂pbar) ''
      {M | M ∈ insert Mhat Ms ∧ ∫⁻ d, hellingerSq (M d) (Mhat d) ∂pbar ≤ ENNReal.ofReal (ε ^ 2)})
    at hle
  have hne : ((fun M => ∫ d, gap M d ∂pbar) ''
      {M | M ∈ insert Mhat Ms ∧ ∫⁻ d, hellingerSq (M d) (Mhat d) ∂pbar ≤
        ENNReal.ofReal (ε ^ 2)}).Nonempty :=
    ⟨_, Mhat, ⟨Set.mem_insert _ _, by simp [hellingerSq_self']⟩, rfl⟩
  obtain ⟨_, ⟨M, ⟨hMins, hfeas⟩, rfl⟩, hval⟩ := exists_lt_of_lt_csSup hne
    (show Δ - η < _ by linarith)
  -- the reference model is not the best response
  have hgapMhat : ∫ d, gap Mhat d ∂pbar ≤ Δ / 2 + η := by
    have e := stop_avg_eq alg (gap Mhat) hg hg0 L π0 Mhat T hg hg0 hg1
    rw [ofReal_mul_integral pbar hg hg0 hg1 T] at e
    have b1 : ∫⁻ h, ENNReal.ofReal (∑ t : Fin T, stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
        polGap alg (gap Mhat) t (res t t.isLt.le h)) ∂(histLaw alg' Mhat T) ≤ ENNReal.ofReal L := by
      calc _ ≤ ∫⁻ _h, ENNReal.ofReal L ∂(histLaw alg' Mhat T) :=
            lintegral_mono (fun h => ENNReal.ofReal_le_ofReal (sum_stopWeight_mul_le alg hg0 hL0 h))
        _ = ENNReal.ofReal L := by simp
    have b2 : ∑ t : Fin T, ∫⁻ H, ENNReal.ofReal (1 - stopWeight alg (gap Mhat) L t H) *
        ENNReal.ofReal (gap Mhat π0) ∂(histLaw alg' Mhat t) ≤ ∑ _t : Fin T, ENNReal.ofReal η := by
      gcongr with t _
      calc _ ≤ ∫⁻ _H, ENNReal.ofReal η ∂(histLaw alg' Mhat t) := by
            refine lintegral_mono (fun H => ?_)
            calc _ ≤ 1 * ENNReal.ofReal η := by
                  gcongr
                  · exact ENNReal.ofReal_le_one.2 (by linarith [(stopWeight_mem alg hg0 L t H).1])
              _ = _ := one_mul _
        _ = _ := by simp
    have : ENNReal.ofReal (T * ∫ d, gap Mhat d ∂pbar) ≤ ENNReal.ofReal (L + T * η) := by
      rw [e, ENNReal.ofReal_add hL0 (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b2
      exact add_le_add b1 b2
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have h2 : T * ∫ d, gap Mhat d ∂pbar ≤ T * (Δ / 2 + η) := by rw [hL] at this; linarith
    exact le_of_mul_le_mul_left h2 hTpos
  have hMMs : M ∈ Ms := by
    rcases hMins with rfl | h
    · exfalso
      have : Δ - η < Δ / 2 + η := lt_of_lt_of_le hval hgapMhat
      rw [hη] at this; linarith
    · exact h
  have hMM : IsModel M := hMs M hMMs
  have : IsMarkovKernel M := hMM.1
  -- mean rewards are close on average
  have hmM := measurable_meanReward M
  have hmMh := measurable_meanReward Mhat
  have hΔf_bd : ∀ d, |meanReward M d - meanReward Mhat d| ≤ 1 := fun d => by
    have a := meanReward_mem M hMM d; have b := meanReward_mem Mhat hMhatM d
    rw [abs_le]; constructor <;> linarith
  have hfΔ : ∫ d, |meanReward M d - meanReward Mhat d| ∂pbar ≤ ε := by
    have hpt : ∀ d, ENNReal.ofReal ((meanReward M d - meanReward Mhat d) ^ 2) ≤
        hellingerSq (M d) (Mhat d) := fun d =>
      sq_mean_sub_le_hellingerSq (M d) (Mhat d) (hMM.2 d) (hMhatM.2 d)
    have hsq : ∫ d, (meanReward M d - meanReward Mhat d) ^ 2 ∂pbar ≤ ε ^ 2 := by
      have hi : Integrable (fun d => (meanReward M d - meanReward Mhat d) ^ 2) pbar :=
        integrable_of_bdd pbar ((hmM.sub hmMh).pow_const 2) 1 (fun d => by
          rw [abs_pow, sq_abs]
          have := hΔf_bd d
          nlinarith [abs_nonneg (meanReward M d - meanReward Mhat d), sq_abs (meanReward M d - meanReward Mhat d)])
      have := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun d => sq_nonneg _))
      have h3 : ENNReal.ofReal (∫ d, (meanReward M d - meanReward Mhat d) ^ 2 ∂pbar) ≤
          ENNReal.ofReal (ε ^ 2) := by
        rw [this]; exact (lintegral_mono hpt).trans hfeas
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h3
    have := sq_integral_abs_le pbar (hmM.sub hmMh) 1 hΔf_bd
    have h4 : (∫ d, |meanReward M d - meanReward Mhat d| ∂pbar) ^ 2 ≤ ε ^ 2 := this.trans hsq
    exact (pow_le_pow_iff_left₀ (integral_nonneg (fun d => abs_nonneg _)) hεpos.le
      (by norm_num)).1 h4
  -- gap between optimal values
  set Γ := optValue M - optValue Mhat with hΓ
  have hΓlow : Δ / 2 - 2 * η - ε ≤ Γ := by
    have i1 : Integrable (gap Mhat) pbar := integrable_of_bdd _ hg 1
      (fun d => by rw [abs_of_nonneg (hg0 d)]; exact hg1 d)
    have i2 : Integrable (fun d => |meanReward M d - meanReward Mhat d|) pbar :=
      integrable_of_bdd _ (hmM.sub hmMh).abs 1 (fun d => by rw [abs_abs]; exact hΔf_bd d)
    have i3 : Integrable (gap M) pbar := integrable_of_bdd _ (measurable_gap M) 1
      (fun d => by rw [abs_of_nonneg (gap_mem M hMM d).1]; exact (gap_mem M hMM d).2)
    have e2 : ∫ d, gap M d ∂pbar ≤ ∫ d, (Γ + (gap Mhat d + |meanReward M d - meanReward Mhat d|)) ∂pbar := by
      refine integral_mono i3 ((integrable_const Γ).add (i1.add i2)) (fun d => ?_)
      have := neg_abs_le (meanReward M d - meanReward Mhat d)
      show gap M d ≤ Γ + (gap Mhat d + |meanReward M d - meanReward Mhat d|)
      rw [hΓ]; unfold gap; linarith
    rw [integral_add (f := fun _ => Γ) (g := fun d => gap Mhat d + |meanReward M d - meanReward Mhat d|)
      (integrable_const Γ) (i1.add i2), integral_add i1 i2] at e2
    simp only [integral_const, probReal_univ, one_smul] at e2
    linarith
  have hm : 37 / 100 * Δ ≤ Δ / 2 - 2 * η - ε := by rw [hη]; linarith
  have hΓ0 : 0 ≤ Γ := by linarith
  -- the regret functional and the error functional
  set Φ : (Fin T → D × ℝ × O) → ℝ := fun h => ∑ t : Fin T,
    stopWeight alg (gap Mhat) L t (res t t.isLt.le h) * polGap alg (gap M) t (res t t.isLt.le h)
    with hΦ
  set X : (Fin T → D × ℝ × O) → ℝ := fun h => ∑ t : Fin T,
    stopWeight alg (gap Mhat) L t (res t t.isLt.le h) *
      polGap alg (fun d => |meanReward M d - meanReward Mhat d|) t (res t t.isLt.le h) with hX
  have hmeasΦ : Measurable Φ := Finset.measurable_sum _ (fun t _ =>
    ((measurable_stopWeight alg hg L t).comp (measurable_res _ _)).mul
      ((measurable_polGap alg (measurable_gap M) t).comp (measurable_res _ _)))
  have hmeasX : Measurable X := Finset.measurable_sum _ (fun t _ =>
    ((measurable_stopWeight alg hg L t).comp (measurable_res _ _)).mul
      ((measurable_polGap alg (hmM.sub hmMh).abs t).comp (measurable_res _ _)))
  have hpath : ∀ h, (Δ / 2 - 2 * η - ε) * T - X h ≤ Φ h := fun h =>
    pathwise_bound alg M Mhat hMM hMhatM hL0 h hΓ0 hΓlow (by rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith) hTpos.le)
  -- expected error under the reference model
  have hEX : ∫⁻ h, ENNReal.ofReal (X h) ∂(histLaw alg' Mhat T) ≤ ENNReal.ofReal (T * ε) := by
    have e := stop_avg_eq alg (gap Mhat) hg hg0 L π0 Mhat T
      (φ := fun d => |meanReward M d - meanReward Mhat d|) (hmM.sub hmMh).abs
      (fun d => abs_nonneg _) hΔf_bd
    rw [ofReal_mul_integral pbar (φ := fun d => |meanReward M d - meanReward Mhat d|)
      (hmM.sub hmMh).abs (fun d => abs_nonneg _) hΔf_bd T] at e
    calc ∫⁻ h, ENNReal.ofReal (X h) ∂(histLaw alg' Mhat T) ≤
        ENNReal.ofReal (T * ∫ d, |meanReward M d - meanReward Mhat d| ∂pbar) := by
          rw [e]; exact le_self_add
      _ ≤ ENNReal.ofReal (T * ε) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hfΔ (Nat.cast_nonneg _))
  -- the good event
  set A := {h : Fin T → D × ℝ × O | Δ / 5 * T ≤ Φ h} with hA
  have hAmeas : MeasurableSet A := measurableSet_le measurable_const hmeasΦ
  have hAc : Aᶜ ⊆ {h | ENNReal.ofReal (17 / 100 * Δ * T) ≤ ENNReal.ofReal (X h)} := by
    intro h hh
    simp only [Set.mem_compl_iff, hA, Set.mem_ofPred_eq, not_le] at hh
    simp only [Set.mem_ofPred_eq]
    apply ENNReal.ofReal_le_ofReal
    have := hpath h
    have := mul_le_mul_of_nonneg_right hm hTpos.le
    linarith
  have hPAc : (histLaw alg' Mhat T Aᶜ).toReal ≤ ε / (17 / 100 * Δ) := by
    have hmk := mul_meas_ge_le_lintegral₀ (μ := histLaw alg' Mhat T)
      (hmeasX.ennreal_ofReal.aemeasurable) (ENNReal.ofReal (17 / 100 * Δ * T))
    have h5 : ENNReal.ofReal (17 / 100 * Δ * T) * histLaw alg' Mhat T Aᶜ ≤ ENNReal.ofReal (T * ε) :=
      (mul_le_mul_of_nonneg_left (measure_mono hAc) bot_le).trans (hmk.trans hEX)
    have h6 : (17 / 100 * Δ * T) * (histLaw alg' Mhat T Aᶜ).toReal ≤ T * ε := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h5
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]
    have h7 : (T : ℝ) * ((histLaw alg' Mhat T Aᶜ).toReal * (17 / 100 * Δ)) ≤ T * ε := by linarith
    exact le_of_mul_le_mul_left h7 hTpos
  have hPA : 38 / 100 ≤ (histLaw alg' Mhat T A).toReal := by
    have hsum := measure_add_measure_compl (μ := histLaw alg' Mhat T) hAmeas
    rw [measure_univ] at hsum
    have h7 : (histLaw alg' Mhat T A).toReal + (histLaw alg' Mhat T Aᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]; simp
    have h8 : ε / (17 / 100 * Δ) ≤ 62 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  -- change of measure
  have hkey := histLaw_le_add alg' M Mhat T (c ^ 2) (sq_nonneg c) (by
    calc (T : ℝ≥0∞) * ∫⁻ d, hellingerSq (M d) (Mhat d) ∂(avgActionDist alg' Mhat T)
        ≤ (T : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2) := by gcongr
      _ = ENNReal.ofReal (c ^ 2) := by
          rw [← hTε, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]) hAmeas
  have hq := rpow_quarter_le hc0.le hc
  have hc2 : c ^ 2 ≤ 1 / 10 ^ 16 := by
    calc c ^ 2 ≤ (1 / 10 ^ 8) ^ 2 := pow_le_pow_left₀ hc0.le hc 2
      _ = 1 / 10 ^ 16 := by norm_num
  have hPAM : 37 / 100 ≤ (histLaw alg' M T A).toReal := by linarith
  -- regret
  have hreg := lintegral_stop_le_expRegret alg (gap Mhat) hg hg0 L π0 M hMM T
  have hmk2 := mul_meas_ge_le_lintegral₀ (μ := histLaw alg' M T)
      (hmeasΦ.ennreal_ofReal.aemeasurable) (ENNReal.ofReal (Δ / 5 * T))
  have hAsub : A ⊆ {h | ENNReal.ofReal (Δ / 5 * T) ≤ ENNReal.ofReal (Φ h)} := fun h hh =>
    ENNReal.ofReal_le_ofReal hh
  have h9 : ENNReal.ofReal (Δ / 5 * T) * histLaw alg' M T A ≤ ENNReal.ofReal (expRegret alg M T) :=
    (mul_le_mul_of_nonneg_left (measure_mono hAsub) bot_le).trans (hmk2.trans hreg)
  have h10 : ENNReal.ofReal (Δ / 5 * T * (histLaw alg' M T A).toReal) ≤
      ENNReal.ofReal (expRegret alg M T) := by
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [ENNReal.ofReal_le_ofReal_iff'] at h10
  refine ⟨M, hMMs, ?_⟩
  rcases h10 with h10 | h10
  · have : Δ / 5 * T * (37 / 100) ≤ Δ / 5 * T * (histLaw alg' M T A).toReal :=
      mul_le_mul_of_nonneg_left hPAM (by positivity)
    exact final_arith Δs Δ T _ hlt hTpos hΔspos.le (this.trans h10)
  · exfalso
    have : 0 < Δ / 5 * T * (histLaw alg' M T A).toReal := by
      apply mul_pos (by positivity); linarith
    linarith

end FoundationsRL.DECLower.LB

universe u
open FoundationsRL.DECLower.LB in
theorem FoundationsRL.DECLower.LB.solution_main :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ (D O : Type u) [MeasurableSpace D] [MeasurableSpace O]
        (Ms : Set (Kernel D (ℝ × O))),
        (∀ M ∈ Ms, FoundationsRL.DECLower.IsModel M) →
        ∀ T : ℕ, 1 ≤ T →
        10 * (c / Real.sqrt T) ≤ FoundationsRL.DECLower.constrainedDEC (c / Real.sqrt T) Ms →
        ∀ alg : FoundationsRL.DECLower.Algorithm D O, ∃ M ∈ Ms,
          C * FoundationsRL.DECLower.constrainedDEC (c / Real.sqrt T) Ms * T ≤
            FoundationsRL.DECLower.expRegret alg M T := by
  refine ⟨1 / 10 ^ 8, by norm_num, 1 / 20, by norm_num, ?_⟩
  intro c hc0 hc D O _ _ Ms hMs T hT hdec alg
  exact core_lower_bound c hc0 hc Ms hMs T hT hdec alg

open MeasureTheory ProbabilityTheory in
theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ (D O : Type u) [MeasurableSpace D] [MeasurableSpace O]
        (Ms : Set (Kernel D (ℝ × O))),
        (∀ M ∈ Ms, FoundationsRL.DECLower.IsModel M) →
        ∀ T : ℕ, 1 ≤ T →
        10 * (c / Real.sqrt T) ≤ FoundationsRL.DECLower.constrainedDEC (c / Real.sqrt T) Ms →
        ∀ alg : FoundationsRL.DECLower.Algorithm D O, ∃ M ∈ Ms,
          C * FoundationsRL.DECLower.constrainedDEC (c / Real.sqrt T) Ms * T ≤
            FoundationsRL.DECLower.expRegret alg M T :=
  FoundationsRL.DECLower.LB.solution_main
