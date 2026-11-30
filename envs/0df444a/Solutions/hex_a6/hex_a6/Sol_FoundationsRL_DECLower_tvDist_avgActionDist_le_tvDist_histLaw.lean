-- Prove2me | solution 1 for FoundationsRL.DECLower.tvDist_avgActionDist_le_tvDist_histLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:44:48.232196+00:00
-- url     : https://prove2.me/submissions/13050cea-4848-4b59-8aa3-f06a1d8041a7

import Mathlib
import Definitions.hex_df.hex_e4.Def_FoundationsRL_DECLower_IsModel
import Definitions.hex_b5.hex_fd.Def_FoundationsRL_DECLower_constrainedDEC
import Definitions.hex_a4.hex_53.Def_FoundationsRL_DECLower_expRegret
import Definitions.hex_9b.hex_cd.Def_FoundationsRL_DECLower_avgActionDist
import Definitions.hex_89.hex_5a.Def_FoundationsRL_DECLower_hellingerSq
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_fc.hex_1f.Def_FoundationsRL_DECLower_meanReward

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

namespace FoundationsRL.DECLower.LB.TV

section Gen
variable {Z : Type*} [MeasurableSpace Z]

lemma toReal_measure_le_one (μ : Measure Z) [IsProbabilityMeasure μ] (s : Set Z) :
    (μ s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma abs_sub_le_one' {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x - y| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

lemma bddAbove_tv (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun s : {s : Set Z // MeasurableSet s} =>
      |(μ s.1).toReal - (ν s.1).toReal|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact abs_sub_le_one' ENNReal.toReal_nonneg (toReal_measure_le_one μ _) ENNReal.toReal_nonneg
    (toReal_measure_le_one ν _)

lemma le_tvDist (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Z} (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ tvDist μ ν :=
  le_ciSup (f := fun s : {s : Set Z // MeasurableSet s} => |(μ s.1).toReal - (ν s.1).toReal|)
    (bddAbove_tv μ ν) ⟨A, hA⟩

lemma tvDist_nonneg (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ tvDist μ ν :=
  (abs_nonneg _).trans (le_tvDist μ ν MeasurableSet.empty)

lemma tvDist_le_one (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν ≤ 1 := by
  unfold tvDist
  have : Nonempty {s : Set Z // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun s => abs_sub_le_one' ENNReal.toReal_nonneg (toReal_measure_le_one μ _)
    ENNReal.toReal_nonneg (toReal_measure_le_one ν _)

/-- difference of integrals as an integral against the density difference -/
lemma diff_eq (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Z → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1) :
    ∫ z, f z ∂μ - ∫ z, f z ∂ν = ∫ z, ((μ.rnDeriv (μ + ν) z).toReal -
      (ν.rnDeriv (μ + ν) z).toReal) * f z ∂(μ + ν) := by
  have hμl : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνl : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have ha : Integrable (fun z => (μ.rnDeriv (μ + ν) z).toReal) (μ + ν) :=
    Measure.integrable_toReal_rnDeriv
  have hb' : Integrable (fun z => (ν.rnDeriv (μ + ν) z).toReal) (μ + ν) :=
    Measure.integrable_toReal_rnDeriv
  have h1 := ha.mul_bdd (c := 1) hf.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact hb z)
  have h2 := hb'.mul_bdd (c := 1) hf.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact hb z)
  rw [← integral_toReal_rnDeriv_mul hμl, ← integral_toReal_rnDeriv_mul hνl, ← integral_sub h1 h2]
  congr 1; funext z; ring

/-- functions with values in `[0,1]` are controlled by total variation -/
theorem abs_integral_sub_le_tvDist (μ ν : Measure Z) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (g : Z → ℝ) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hg1 : ∀ z, g z ≤ 1) :
    |∫ z, g z ∂μ - ∫ z, g z ∂ν| ≤ tvDist μ ν := by
  set a : Z → ℝ := fun z => (μ.rnDeriv (μ + ν) z).toReal
  set b : Z → ℝ := fun z => (ν.rnDeriv (μ + ν) z).toReal
  have ham : Measurable a := (μ.measurable_rnDeriv (μ + ν)).ennreal_toReal
  have hbm : Measurable b := (ν.measurable_rnDeriv (μ + ν)).ennreal_toReal
  have ha : Integrable a (μ + ν) := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b (μ + ν) := Measure.integrable_toReal_rnDeriv
  have habs : ∀ {f : Z → ℝ}, Measurable f → (∀ z, |f z| ≤ 1) →
      Integrable (fun z => (a z - b z) * f z) (μ + ν) := fun hf hfb =>
    (ha.sub hb).mul_bdd (c := 1) hf.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hfb z)
  have hgb : ∀ z, |g z| ≤ 1 := fun z => by rw [abs_le]; constructor <;> linarith [hg0 z, hg1 z]
  have hind : ∀ {A : Set Z}, MeasurableSet A → ∀ z, |A.indicator (1 : Z → ℝ) z| ≤ 1 := by
    intro A _ z
    by_cases hz : z ∈ A <;> simp [hz]
  have hset : ∀ {A : Set Z}, MeasurableSet A →
      ∫ z, (a z - b z) * A.indicator (1 : Z → ℝ) z ∂(μ + ν) = (μ A).toReal - (ν A).toReal := by
    intro A hA
    rw [← diff_eq μ ν _ (measurable_one.indicator hA) (hind hA), integral_indicator_one hA,
      integral_indicator_one hA]
    rfl
  set A : Set Z := {z | b z < a z}
  set B : Set Z := {z | a z < b z}
  have hA : MeasurableSet A := measurableSet_lt hbm ham
  have hB : MeasurableSet B := measurableSet_lt ham hbm
  rw [diff_eq μ ν g hg hgb, abs_le]
  constructor
  · have hle : ∫ z, (a z - b z) * B.indicator (1 : Z → ℝ) z ∂(μ + ν) ≤
        ∫ z, (a z - b z) * g z ∂(μ + ν) := by
      refine integral_mono (habs (measurable_one.indicator hB) (hind hB)) (habs hg hgb) fun z => ?_
      by_cases hz : z ∈ B
      · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
        have : a z < b z := hz
        nlinarith [hg1 z]
      · simp only [Set.indicator_of_notMem hz, mul_zero]
        have : b z ≤ a z := not_lt.1 hz
        nlinarith [hg0 z]
    rw [hset hB] at hle
    have := le_tvDist μ ν hB
    have := neg_abs_le ((μ B).toReal - (ν B).toReal)
    linarith
  · have hle : ∫ z, (a z - b z) * g z ∂(μ + ν) ≤
        ∫ z, (a z - b z) * A.indicator (1 : Z → ℝ) z ∂(μ + ν) := by
      refine integral_mono (habs hg hgb) (habs (measurable_one.indicator hA) (hind hA)) fun z => ?_
      by_cases hz : z ∈ A
      · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
        have : b z < a z := hz
        nlinarith [hg1 z]
      · simp only [Set.indicator_of_notMem hz, mul_zero]
        have : a z ≤ b z := not_lt.1 hz
        nlinarith [hg0 z]
    rw [hset hA] at hle
    have := le_tvDist μ ν hA
    have := le_abs_self ((μ A).toReal - (ν A).toReal)
    linarith

/-- `(E_μ g - E_ν g)² ≤ D²_H(μ,ν)` for `g` with values in `[0,1]` -/
theorem sq_integral_sub_le_hellingerSq (μ ν : Measure Z) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (g : Z → ℝ) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hg1 : ∀ z, g z ≤ 1) :
    (∫ z, g z ∂μ - ∫ z, g z ∂ν) ^ 2 ≤ (hellingerSq μ ν).toReal := by
  set lam := μ + ν
  set a : Z → ℝ := fun z => (μ.rnDeriv lam z).toReal
  set b : Z → ℝ := fun z => (ν.rnDeriv lam z).toReal
  have ha : Integrable a lam := Measure.integrable_toReal_rnDeriv
  have hb : Integrable b lam := Measure.integrable_toReal_rnDeriv
  have ha0 : ∀ z, 0 ≤ a z := fun z => ENNReal.toReal_nonneg
  have hb0 : ∀ z, 0 ≤ b z := fun z => ENNReal.toReal_nonneg
  set d : Z → ℝ := fun z => g z - 1 / 2
  have hdm : Measurable d := hg.sub measurable_const
  have hdb : ∀ z, |d z| ≤ 1 / 2 := by
    intro z; simp only [d]; rw [abs_le]
    constructor <;> linarith [hg0 z, hg1 z]
  have hgi : ∀ (m : Measure Z) [IsProbabilityMeasure m], Integrable g m := fun m _ =>
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hg0 z, hg1 z])
  have eΔ : ∫ z, g z ∂μ - ∫ z, g z ∂ν = ∫ z, (a z - b z) * d z ∂lam := by
    rw [← diff_eq μ ν d hdm (fun z => (hdb z).trans (by norm_num))]
    simp only [d]
    rw [integral_sub (hgi μ) (integrable_const _), integral_sub (hgi ν) (integrable_const _)]
    simp
  set Δ := ∫ z, g z ∂μ - ∫ z, g z ∂ν
  set H := ∫ z, (Real.sqrt (a z) - Real.sqrt (b z)) ^ 2 ∂lam with hH_def
  have hHint := integrable_sq_sqrt_sub lam ha hb ha0 hb0
  have hH0 : 0 ≤ H := integral_nonneg (fun z => sq_nonneg _)
  have hsum := dens_sum_ae μ ν
  have hlam : lam.real Set.univ = 2 := by
    simp [lam, measureReal_def, ENNReal.toReal_add]; norm_num
  have had : Integrable (fun z => (a z - b z) * d z) lam :=
    (ha.sub hb).mul_bdd (c := 1 / 2) hdm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hdb z)
  have bound : ∀ t : ℝ, 0 < t → |Δ| ≤ H / (4 * t) + t := by
    intro t ht
    rw [eΔ]
    calc |∫ z, (a z - b z) * d z ∂lam| ≤ ∫ z, |(a z - b z) * d z| ∂lam :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, ((Real.sqrt (a z) - Real.sqrt (b z)) ^ 2 / (4 * t) + t / 2) ∂lam := by
          refine integral_mono_ae had.abs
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
  rw [hellingerSq_eq_ofReal, ENNReal.toReal_ofReal hH0]
  exact hΔ

theorem tvDist_le_sqrt_hellingerSq (μ ν : Measure Z) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvDist μ ν ≤ Real.sqrt (hellingerSq μ ν).toReal := by
  unfold tvDist
  have : Nonempty {s : Set Z // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => Real.abs_le_sqrt ?_
  have := sq_integral_sub_le_hellingerSq μ ν (s.1.indicator 1) (measurable_one.indicator s.2)
    (fun z => by by_cases hz : z ∈ s.1 <;> simp [hz])
    (fun z => by by_cases hz : z ∈ s.1 <;> simp [hz])
  rwa [integral_indicator_one s.2, integral_indicator_one s.2] at this

theorem hellingerSq_le_two (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSq μ ν ≤ 2 := by
  rw [hellingerSq_eq_ofReal, integral_sq_sqrt_sub_eq]
  have : 0 ≤ ∫ z, Real.sqrt (μ.rnDeriv (μ + ν) z).toReal *
      Real.sqrt (ν.rnDeriv (μ + ν) z).toReal ∂(μ + ν) :=
    integral_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ENNReal.ofReal (2 - 2 * _) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 := ENNReal.ofReal_ofNat 2

theorem hellingerSq_ne_top (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSq μ ν ≠ ∞ := by
  rw [hellingerSq_eq_ofReal]; exact ENNReal.ofReal_ne_top

end Gen

end FoundationsRL.DECLower.LB.TV


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

section DPI
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- average-action probability of a set as an expectation over the full history -/
noncomputable def avgG (alg : Algorithm D O) (T : ℕ) (A : Set D) (h : Fin T → D × ℝ × O) :
    ℝ≥0∞ :=
  (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, alg.p t (res t t.isLt.le h) A

lemma measurable_avgG (alg : Algorithm D O) (T : ℕ) {A : Set D} (hA : MeasurableSet A) :
    Measurable (avgG alg T A) := by
  unfold avgG
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  exact ((alg.p t).measurable_coe hA).comp (measurable_res _ _)

lemma avgG_le_one (alg : Algorithm D O) (T : ℕ) (A : Set D) (h : Fin T → D × ℝ × O) :
    avgG alg T A h ≤ 1 := by
  unfold avgG
  have hs : ∑ t : Fin T, alg.p t (res t t.isLt.le h) A ≤ T := by
    calc ∑ t : Fin T, alg.p t (res t t.isLt.le h) A ≤ ∑ _t : Fin T, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun t _ => by have := alg.markov t; exact prob_le_one
      _ = T := by simp
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  calc (T : ℝ≥0∞)⁻¹ * ∑ t : Fin T, alg.p t (res t t.isLt.le h) A ≤ (T : ℝ≥0∞)⁻¹ * T :=
        mul_le_mul_of_nonneg_left hs bot_le
    _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hT.ne') (ENNReal.natCast_ne_top T)

lemma avgActionDist_apply_eq (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    {T : ℕ} (hT : 1 ≤ T) {A : Set D} (hA : MeasurableSet A) :
    avgActionDist alg K T A = ∫⁻ h, avgG alg T A h ∂(histLaw alg K T) := by
  have hT0 : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  have e1 := lintegral_avgActionDist alg K T (φ := A.indicator 1) (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at e1
  have e2 : ∀ t : Fin T, ∫⁻ H, ∫⁻ d, A.indicator 1 d ∂(alg.p t H) ∂(histLaw alg K t) =
      ∫⁻ H, alg.p t H A ∂(histLaw alg K t) := fun t => by
    simp_rw [lintegral_indicator_one hA]
  simp_rw [e2] at e1
  rw [← lintegral_histLaw_sum_res alg K T (fun t H => alg.p t H A)
    (fun t => (alg.p t).measurable_coe hA)] at e1
  unfold avgG
  have hm : Measurable (fun h : Fin T → D × ℝ × O => ∑ t : Fin T, alg.p t (res t t.isLt.le h) A) :=
    Finset.measurable_sum _ fun t _ => ((alg.p t).measurable_coe hA).comp (measurable_res _ _)
  rw [lintegral_const_mul _ hm, ← e1,
    ENNReal.inv_mul_cancel_left hT0 (ENNReal.natCast_ne_top T)]

theorem tvDist_avgActionDist_le_tvDist_histLaw' (alg : Algorithm D O) (M M' : Kernel D (ℝ × O))
    [IsMarkovKernel M] [IsMarkovKernel M'] (T : ℕ) :
    tvDist (avgActionDist alg M T) (avgActionDist alg M' T)
      ≤ tvDist (histLaw alg M T) (histLaw alg M' T) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h0 : ∀ K : Kernel D (ℝ × O), avgActionDist alg K 0 = 0 := fun K => by
      simp [avgActionDist]
    rw [h0, h0]
    have : tvDist (0 : Measure D) 0 = 0 := by simp [tvDist]
    rw [this]
    exact TV.tvDist_nonneg _ _
  have := isProbabilityMeasure_avgActionDist alg M hT
  have := isProbabilityMeasure_avgActionDist alg M' hT
  unfold tvDist
  have : Nonempty {s : Set D // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  set g : (Fin T → D × ℝ × O) → ℝ := fun h => (avgG alg T s.1 h).toReal
  have hg : Measurable g := (measurable_avgG alg T s.2).ennreal_toReal
  have hconv : ∀ (K : Kernel D (ℝ × O)) [IsMarkovKernel K],
      (avgActionDist alg K T s.1).toReal = ∫ h, g h ∂(histLaw alg K T) := by
    intro K _
    rw [avgActionDist_apply_eq alg K hT s.2, integral_toReal
      (measurable_avgG alg T s.2).aemeasurable (ae_of_all _ fun h =>
        (avgG_le_one alg T s.1 h).trans_lt ENNReal.one_lt_top)]
  rw [hconv M, hconv M']
  exact TV.abs_integral_sub_le_tvDist _ _ g hg (fun h => ENNReal.toReal_nonneg)
    (fun h => ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact avgG_le_one alg T s.1 h))

end DPI

end FoundationsRL.DECLower.LB

theorem solution {D O : Type*} [MeasurableSpace D]
    [MeasurableSpace O] (alg : FoundationsRL.DECLower.Algorithm D O)
    (M M' : ProbabilityTheory.Kernel D (ℝ × O))
    [ProbabilityTheory.IsMarkovKernel M] [ProbabilityTheory.IsMarkovKernel M'] (T : ℕ) :
    FoundationsRL.DECLower.tvDist (FoundationsRL.DECLower.avgActionDist alg M T)
        (FoundationsRL.DECLower.avgActionDist alg M' T)
      ≤ FoundationsRL.DECLower.tvDist (FoundationsRL.DECLower.histLaw alg M T)
        (FoundationsRL.DECLower.histLaw alg M' T) :=
  FoundationsRL.DECLower.LB.tvDist_avgActionDist_le_tvDist_histLaw' alg M M' T
