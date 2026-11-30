-- Prove2me | solution 1 for IncoherentPurity.Adaptive.adaptive_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:44:54.11018+00:00
-- url     : https://prove2.me/submissions/597d2e0f-9d1a-4fe1-a563-ab095e8ce73f

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments
import Theorems.hex_76.hex_aa.Thm_IncoherentPurity_Adaptive_adaptive_variance

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

variable {d : ℕ}

theorem aux_au_col_meas (hd : 0 < d) :
    Measurable (fun U : Unitary d => fun i => (U.val) i ⟨0,hd⟩) := by
  apply Continuous.measurable
  exact continuous_pi fun i => (continuous_subtype_val.matrix_elem i (⟨0, hd⟩ : Fin d))

theorem aux_au_pureHaar_eq (hd : 0 < d) (H : HaarBasis d) :
    pureHaar H = H.law.map (fun U => fun i => (U.val) i ⟨0,hd⟩) := by
  unfold pureHaar; rw [dif_pos hd]

theorem aux_au_pureHaar_prob (hd : 0 < d) (H : HaarBasis d) : IsProbabilityMeasure (pureHaar H) := by
  have := H.probability
  rw [aux_au_pureHaar_eq hd H]
  exact Measure.isProbabilityMeasure_map (aux_au_col_meas hd).aemeasurable

theorem aux_au_pureHaar_ae (hd : 0 < d) (H : HaarBasis d) :
    ∀ᵐ v ∂pureHaar H, ∀ i, ‖v i‖ ≤ 1 := by
  rw [aux_au_pureHaar_eq hd H, ae_map_iff (aux_au_col_meas hd).aemeasurable]
  · exact Filter.Eventually.of_forall (fun U i => entry_norm_bound_of_unitary U.2 i _)
  · have : {v : Fin d → ℂ | ∀ i, ‖v i‖ ≤ 1} = ⋂ i, {v | ‖v i‖ ≤ 1} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) measurable_const)

theorem aux_au_outer_int (hd : 0 < d) (H : HaarBasis d) (i j : Fin d) :
    Integrable (fun v => outer v i j) (pureHaar H) := by
  have := aux_au_pureHaar_prob hd H
  refine Integrable.of_bound (C := 1) ?_ ?_
  · exact (Continuous.measurable (by unfold outer; fun_prop)).aestronglyMeasurable
  · filter_upwards [aux_au_pureHaar_ae hd H] with v hv
    unfold outer
    rw [norm_mul, norm_star]
    nlinarith [hv i, hv j, norm_nonneg (v i), norm_nonneg (v j)]

/-- the effects of the uniform POVM `d |v⟩⟨v| dv` -/
def aux_au_E (H : HaarBasis d) (A : Set (Fin d → ℂ)) : Op d :=
  Matrix.of fun i j => ∫ v, A.indicator (fun v => (d:ℂ) * outer v i j) v ∂pureHaar H

theorem aux_au_ind_int (hd : 0 < d) (H : HaarBasis d) (A : Set (Fin d → ℂ)) (hA : MeasurableSet A)
    (i j : Fin d) :
    Integrable (fun v => A.indicator (fun v => (d:ℂ) * outer v i j) v) (pureHaar H) :=
  ((aux_au_outer_int hd H i j).const_mul _).indicator hA

theorem aux_au_trace_E (hd : 0 < d) (H : HaarBasis d) (M : Op d) (A : Set (Fin d → ℂ))
    (hA : MeasurableSet A) :
    (M * aux_au_E H A).trace = ∫ v, A.indicator (fun v => (d:ℂ) * (M * outer v).trace) v ∂pureHaar H := by
  set m : Fin d → Fin d → ℂ := fun i j => M i j with hmdef
  let F : Fin d → Fin d → (Fin d → ℂ) → ℂ := fun i j v => A.indicator (fun v => (d:ℂ) * (v i * star (v j))) v
  have hI : ∀ i j, Integrable (F i j) (pureHaar H) := fun i j => aux_au_ind_int hd H A hA i j
  have hpt : (fun v => A.indicator (fun v => (d:ℂ) * (M * outer v).trace) v) =
      fun v => ∑ i, ∑ j, m i j * F j i v := by
    funext v
    by_cases hv : v ∈ A
    · simp only [F, m, Set.indicator_of_mem hv, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum,
        outer]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    · simp [F, Set.indicator_of_notMem hv]
  rw [hpt, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hI j i).const_mul _))]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, aux_au_E, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => (hI j i).const_mul _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul]
  rfl

theorem aux_au_dot_E (hd : 0 < d) (H : HaarBasis d) (x : Fin d → ℂ) (A : Set (Fin d → ℂ))
    (hA : MeasurableSet A) :
    star x ⬝ᵥ (aux_au_E H A *ᵥ x) =
      ∫ v, A.indicator (fun v => (d:ℂ) * (star x ⬝ᵥ (outer v *ᵥ x))) v ∂pureHaar H := by
  have h1 : star x ⬝ᵥ (aux_au_E H A *ᵥ x) = (vecMulVec x (star x) * aux_au_E H A).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp; ring
  have h2 : ∀ v, star x ⬝ᵥ (outer v *ᵥ x) = (vecMulVec x (star x) * outer v).trace := by
    intro v
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp; ring
  rw [h1, aux_au_trace_E hd H _ A hA]
  simp only [h2]

theorem aux_au_integral_cplx_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℂ)
    (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ ∫ ω, g ω ∂μ := by
  have : g = fun ω => ((g ω).re : ℂ) := funext (fun ω => Complex.ext (by simp)
    (by simp; exact ((Complex.nonneg_iff.mp (hg ω)).2).symm))
  have h2 : ∫ ω, g ω ∂μ = ∫ ω, ((g ω).re : ℂ) ∂μ := by
    conv_lhs => rw [this]
  rw [h2, integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun ω => (Complex.nonneg_iff.mp (hg ω)).1)

theorem aux_au_E_psd (hd : 0 < d) (H : HaarBasis d) (A : Set (Fin d → ℂ)) (hA : MeasurableSet A) :
    (aux_au_E H A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · ext i j
    simp only [conjTranspose_apply, aux_au_E, Matrix.of_apply]
    show (starRingEnd ℂ) (∫ v, A.indicator (fun v => (d:ℂ) * outer v j i) v ∂pureHaar H) = _
    rw [← integral_conj]
    congr 1; funext v
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
      simp only [outer, map_mul, map_natCast, Complex.star_def, Complex.conj_conj]; ring
    · simp [hv]
  · rw [aux_au_dot_E hd H x A hA]
    refine aux_au_integral_cplx_nonneg _ _ (fun v => ?_)
    refine Set.indicator_nonneg (fun v _ => ?_) v
    refine mul_nonneg (by exact_mod_cast Nat.zero_le d) ?_
    exact (posSemidef_vecMulVec_self_star v).dotProduct_mulVec_nonneg x

theorem aux_au_E_univ (hd : 0 < d) (H : HaarBasis d) : aux_au_E H Set.univ = 1 := by
  have hm := (haar_moments hd H 1).2
  ext a b
  have := congrFun (congrFun hm (fun _ => a)) (fun _ => b)
  simp only [Matrix.of_apply, tensorPower, Fin.prod_univ_one] at this
  simp only [aux_au_E, Matrix.of_apply, Set.indicator_univ]
  rw [integral_const_mul, this]
  simp [permutationOp, Matrix.one_apply, funext_iff]
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hab : a = b
  · simp [hab, hd']
  · simp [hab]
theorem aux_au_unitary_compact (d : ℕ) : CompactSpace (Unitary d) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hcl : IsClosed (unitaryGroup (Fin d) ℂ : Set (Op d)) := isClosed_unitary
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ
      (fun _ : Fin d => Metric.closedBall (0:ℂ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  refine hK.of_isClosed_subset hcl ?_
  intro U hU i _ j _
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

theorem aux_au_haar_exists (d : ℕ) : Nonempty (HaarBasis d) := by
  have := aux_au_unitary_compact d
  let K₀ : TopologicalSpace.PositiveCompacts (Unitary d) := ⊤
  let μ : Measure (Unitary d) := Measure.haarMeasure K₀
  have h1 : μ Set.univ = 1 := by
    have := Measure.haarMeasure_self (K₀ := K₀)
    simpa [K₀] using this
  refine ⟨⟨μ, ⟨h1⟩, fun U => ?_⟩⟩
  exact Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := μ) U
instance aux_au_secondCountable (d : ℕ) : SecondCountableTopology (Op d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

instance aux_au_sc_state (d : ℕ) : SecondCountableTopology (State d) :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance aux_au_sc_herm (d : ℕ) : SecondCountableTopology {B : Op d // B.IsHermitian} :=
  TopologicalSpace.Subtype.secondCountableTopology _

section L2
open scoped Matrix.Norms.L2Operator

theorem aux_au_cfc_cont {d : ℕ} (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun B : {B : Op d // B.IsHermitian} => cfc f B.val) := by
  refine Continuous.cfc_of_mem_nhdsSet (s := Set.univ) f (by simp) continuous_subtype_val
    (fun B => B.2.isSelfAdjoint) hf.continuousOn

end L2

theorem aux_au_q_nonneg {d : ℕ} (ρ : State d) (U : Unitary d) (i : Fin d) :
    0 ≤ basisProb ρ.val U i := by
  have h : (star U.val * ρ.val * U.val).PosSemidef := by
    have := ρ.2.1.conjTranspose_mul_mul_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  have := h.diag_nonneg (i := i)
  unfold basisProb
  exact (Complex.nonneg_iff.mp this).1

theorem aux_au_q_sum {d : ℕ} (ρ : State d) (U : Unitary d) :
    ∑ i, basisProb ρ.val U i = 1 := by
  unfold basisProb
  have h1 : (star U.val * ρ.val * U.val).trace = 1 := by
    have : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, this, Matrix.one_mul]
    exact ρ.2.2
  have := congrArg Complex.re h1
  simpa [Matrix.trace, Complex.re_sum] using this

theorem aux_au_obs_eq {d : ℕ} (ρ B : Op d) (hB : B.IsHermitian) :
    observableLaw ρ B = ∑ i, ENNReal.ofReal (basisProb ρ hB.eigenvectorUnitary i) •
      Measure.dirac (hB.eigenvalues i) := by
  unfold observableLaw; rw [dif_pos hB]

theorem aux_au_obs_apply {d : ℕ} (ρ B : Op d) (hB : B.IsHermitian) (S : Set ℝ) :
    observableLaw ρ B S = ∑ i, ENNReal.ofReal (basisProb ρ hB.eigenvectorUnitary i) *
      S.indicator 1 (hB.eigenvalues i) := by
  rw [aux_au_obs_eq ρ B hB]
  simp [Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply]

theorem aux_au_obs_prob {d : ℕ} (ρ : State d) (B : Op d) (hB : B.IsHermitian) :
    IsProbabilityMeasure (observableLaw ρ.val B) := by
  constructor
  rw [aux_au_obs_apply ρ.val B hB]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => aux_au_q_nonneg ρ _ i), aux_au_q_sum]
  simp

theorem aux_au_trace_cfc {d : ℕ} (ρ B : Op d) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (ρ * cfc f B).trace.re = ∑ i, basisProb ρ hB.eigenvectorUnitary i * f (hB.eigenvalues i) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Op d := (hB.eigenvectorUnitary : Op d)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, basisProb]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Function.comp, U]

/-- clamp approximations of the indicator of `Iic x` -/
def aux_au_clamp (x : ℝ) (k : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (1 - (k:ℝ) * (t - x)))

theorem aux_au_clamp_cont (x : ℝ) (k : ℕ) : Continuous (aux_au_clamp x k) := by
  unfold aux_au_clamp; fun_prop

theorem aux_au_clamp_tendsto (x t : ℝ) :
    Filter.Tendsto (fun k : ℕ => aux_au_clamp x k t) Filter.atTop
      (nhds ((Set.Iic x).indicator 1 t)) := by
  by_cases ht : t ≤ x
  · have : ∀ k : ℕ, aux_au_clamp x k t = 1 := by
      intro k; unfold aux_au_clamp
      have : 1 ≤ 1 - (k:ℝ) * (t - x) := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      simp [min_eq_left this]
    simp only [this, Set.indicator_of_mem (show t ∈ Set.Iic x from ht), Pi.one_apply]
    exact tendsto_const_nhds
  · push Not at ht
    rw [Set.indicator_of_notMem (show t ∉ Set.Iic x from not_le.mpr ht)]
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (t - x))
    refine tendsto_atTop_of_eventually_const (i₀ := K) (fun k hk => ?_)
    unfold aux_au_clamp
    have hk' : (K:ℝ) ≤ k := by exact_mod_cast hk
    have htx : 0 < t - x := by linarith
    have : 1 < (k:ℝ) * (t - x) := by
      have := (div_lt_iff₀ htx).mp hK
      nlinarith
    have h2 : min 1 (1 - (k:ℝ) * (t - x)) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
    simp [max_eq_left h2]

theorem aux_au_obs_meas {d : ℕ} :
    Measurable (fun p : State d × {B : Op d // B.IsHermitian} => observableLaw p.1.val p.2.val) := by
  have hprob : ∀ p : State d × {B : Op d // B.IsHermitian},
      IsProbabilityMeasure (observableLaw p.1.val p.2.val) := fun p => aux_au_obs_prob p.1 p.2.val p.2.2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (borel_eq_generateFrom_Iic ℝ)
    isPiSystem_Iic ?_
  rintro s ⟨x, rfl⟩
  have hfun : (fun p : State d × {B : Op d // B.IsHermitian} => observableLaw p.1.val p.2.val (Set.Iic x)) =
      fun p => ENNReal.ofReal (∑ i, basisProb p.1.val p.2.2.eigenvectorUnitary i *
        (Set.Iic x).indicator 1 (p.2.2.eigenvalues i)) := by
    funext p
    rw [aux_au_obs_apply _ _ p.2.2, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ENNReal.ofReal_mul (aux_au_q_nonneg _ _ _)]
      congr 1
      by_cases h : p.2.2.eigenvalues i ∈ Set.Iic x <;> simp [h]
    · intro i _
      exact mul_nonneg (aux_au_q_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [hfun]
  refine Measurable.ennreal_ofReal ?_
  refine measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) (p : State d × {B : Op d // B.IsHermitian}) =>
      (p.1.val * cfc (aux_au_clamp x k) p.2.val).trace.re) (fun k => ?_) ?_
  · apply Continuous.measurable
    have h1 := aux_au_cfc_cont (d := d) _ (aux_au_clamp_cont x k)
    have h2 : Continuous (fun p : State d × {B : Op d // B.IsHermitian} =>
        p.1.val * cfc (aux_au_clamp x k) p.2.val) :=
      (continuous_subtype_val.comp continuous_fst).mul (h1.comp continuous_snd)
    exact Complex.continuous_re.comp ((continuous_id.matrix_trace).comp h2)
  · rw [tendsto_pi_nhds]
    intro p
    simp only [aux_au_trace_cfc _ _ p.2.2]
    refine tendsto_finsetSum _ (fun i _ => ?_)
    exact (aux_au_clamp_tendsto x _).const_mul _

/-! ## The POVMs -/

theorem aux_au_trace_outer (M : Op d) (v : Fin d → ℂ) :
    (M * outer v).trace = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp; ring

theorem aux_au_trace_outer_int (hd : 0 < d) (H : HaarBasis d) (M : Op d) :
    Integrable (fun v => (M * outer v).trace) (pureHaar H) := by
  set m : Fin d → Fin d → ℂ := fun i j => M i j with hmdef
  refine (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
    (fun j _ => (aux_au_outer_int hd H j i).const_mul (m i j)))).congr
    (Filter.Eventually.of_forall (fun v => ?_))
  simp [m, Matrix.trace, Matrix.mul_apply]

theorem aux_au_unif_apply (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (A : Set (Fin d → ℂ))
    (hA : MeasurableSet A) :
    uniformLaw H ρ.val A = ENNReal.ofReal ((ρ.val * aux_au_E H A).trace.re) := by
  have := aux_au_pureHaar_prob hd H
  set f : (Fin d → ℂ) → ℝ := fun v => (d:ℝ) * (ρ.val * outer v).trace.re with hf
  have hfnn : ∀ v, 0 ≤ f v := fun v => by
    simp only [f, aux_au_trace_outer]
    exact mul_nonneg (Nat.cast_nonneg d) (Complex.nonneg_iff.mp (ρ.2.1.dotProduct_mulVec_nonneg v)).1
  have hfi : Integrable f (pureHaar H) :=
    ((aux_au_trace_outer_int hd H ρ.val).re).const_mul _
  rw [uniformLaw, withDensity_apply _ hA]
  rw [← ofReal_integral_eq_lintegral_ofReal hfi.restrict (Filter.Eventually.of_forall hfnn)]
  congr 1
  have hre := integral_re (((aux_au_trace_outer_int hd H ρ.val).const_mul (d:ℂ)).indicator hA)
  rw [aux_au_trace_E hd H _ A hA, ← integral_indicator hA]
  change _ = RCLike.re (∫ v, A.indicator (fun v => (d:ℂ) * (ρ.val * outer v).trace) v ∂pureHaar H)
  rw [← hre]
  congr 1; funext v
  by_cases hv : v ∈ A <;> simp [hv, f]

def aux_au_unifK (hd : 0 < d) (H : HaarBasis d) : Kernel (State d) (Fin d → ℂ) :=
  ⟨fun ρ => uniformLaw H ρ.val, by
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp only [aux_au_unif_apply hd H _ A hA]
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    exact Complex.continuous_re.comp (((continuous_subtype_val.mul continuous_const)).matrix_trace)⟩

instance aux_au_unifK_markov (hd : 0 < d) (H : HaarBasis d) : IsMarkovKernel (aux_au_unifK hd H) := by
  refine ⟨fun ρ => ⟨?_⟩⟩
  show uniformLaw H ρ.val Set.univ = 1
  rw [aux_au_unif_apply hd H ρ _ MeasurableSet.univ, aux_au_E_univ hd H, Matrix.mul_one, ρ.2.2]
  simp

def aux_au_unifPOVM (hd : 0 < d) (H : HaarBasis d) : POVM d (Fin d → ℂ) where
  effect := aux_au_E H
  positive := aux_au_E_psd hd H
  total := aux_au_E_univ hd H
  born := aux_au_unifK hd H
  markov := inferInstance
  born_eq := fun ρ A hA => aux_au_unif_apply hd H ρ A hA

theorem aux_au_unifPOVM_born (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    (aux_au_unifPOVM hd H).born ρ = uniformLaw H ρ.val := rfl

def aux_au_specK (B : {B : Op d // B.IsHermitian}) : Kernel (State d) ℝ :=
  ⟨fun ρ => observableLaw ρ.val B.val,
    aux_au_obs_meas.comp (measurable_id.prodMk measurable_const)⟩

instance aux_au_specK_markov (B : {B : Op d // B.IsHermitian}) : IsMarkovKernel (aux_au_specK B) :=
  ⟨fun ρ => aux_au_obs_prob ρ B.val B.2⟩

theorem aux_au_spec_psd (B : Op d) (hB : B.IsHermitian) (S : Set ℝ) :
    (cfc (S.indicator 1) B).PosSemidef := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [posSemidef_diagonal_iff]
  intro i
  simp only [Function.comp_apply]
  by_cases h : hB.eigenvalues i ∈ S <;> simp [h]

def aux_au_specPOVM (B : {B : Op d // B.IsHermitian}) : POVM d ℝ where
  effect S := cfc (S.indicator 1) B.val
  positive S _ := aux_au_spec_psd B.val B.2 S
  total := by
    rw [Set.indicator_univ]; exact cfc_one ℝ B.val
  born := aux_au_specK B
  markov := inferInstance
  born_eq := fun ρ S _ => by
    show observableLaw ρ.val B.val S = _
    rw [aux_au_obs_apply _ _ B.2, aux_au_trace_cfc _ _ B.2, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ENNReal.ofReal_mul (aux_au_q_nonneg _ _ _)]
      congr 1
      by_cases h : B.2.eigenvalues i ∈ S <;> simp [h]
    · intro i _
      exact mul_nonneg (aux_au_q_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem aux_au_specPOVM_born (B : {B : Op d // B.IsHermitian}) (ρ : State d) :
    (aux_au_specPOVM B).born ρ = observableLaw ρ.val B.val := rfl

def aux_au_POVM_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (M : POVM d Ω)
    (g : Ω → Ω') (hg : Measurable g) : POVM d Ω' where
  effect A := M.effect (g ⁻¹' A)
  positive A hA := M.positive _ (hg hA)
  total := by simp [M.total]
  born := M.born.map g
  markov := by have := M.markov; exact Kernel.IsMarkovKernel.map _ hg
  born_eq ρ A hA := by rw [Kernel.map_apply' _ hg _ hA]; exact M.born_eq ρ _ (hg hA)

theorem aux_au_POVM_map_born {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (M : POVM d Ω)
    (g : Ω → Ω') (hg : Measurable g) (ρ : State d) :
    (aux_au_POVM_map M g hg).born ρ = (M.born ρ).map g := by
  show (M.born.map g) ρ = _
  rw [Kernel.map_apply _ hg]

/-! ## The adaptive protocol -/

theorem aux_au_outer_herm (v : Fin d → ℂ) : (outer v).IsHermitian :=
  (posSemidef_vecMulVec_self_star v).isHermitian

theorem aux_au_prelim_herm {n : ℕ} (v : Fin n → (Fin d → ℂ)) : (prelim v).IsHermitian := by
  have hs : ∀ i, (shadow (v i)).IsHermitian := fun i =>
    ((aux_au_outer_herm (v i)).smul (IsSelfAdjoint.all ((d:ℝ)+1))).sub isHermitian_one
  have hsum : (∑ i, shadow (v i)).IsHermitian := isSelfAdjoint_sum _ (fun i _ => hs i)
  exact hsum.smul (IsSelfAdjoint.all _)

theorem aux_au_outer_cont : Continuous (fun v : Fin d → ℂ => outer v) := by
  refine continuous_matrix (fun i j => ?_)
  unfold outer; fun_prop

theorem aux_au_prelim_cont {n : ℕ} : Continuous (fun v : Fin n → (Fin d → ℂ) => prelim v) := by
  have h : Continuous (fun v : Fin n → (Fin d → ℂ) => ∑ i, shadow (v i)) := by
    refine continuous_finsetSum _ (fun i _ => ?_)
    unfold shadow
    exact (((aux_au_outer_cont (d := d)).comp
      (continuous_apply (A := fun _ : Fin n => Fin d → ℂ) i)).const_smul ((d:ℝ)+1)).sub continuous_const
  unfold prelim
  exact Continuous.const_smul (g := fun v : Fin n → (Fin d → ℂ) => ∑ i, shadow (v i)) h (1/(n:ℝ))

theorem aux_au_est_cont {n m : ℕ} :
    Continuous (fun a : (Fin n → (Fin d → ℂ)) × (Fin m → ℝ) => adaptiveEstimate a) := by
  unfold adaptiveEstimate powerSum
  have h1 : Continuous (fun a : (Fin n → (Fin d → ℂ)) × (Fin m → ℝ) => ((prelim a.1) ^ 2).trace.re) :=
    Complex.continuous_re.comp ((aux_au_prelim_cont.comp continuous_fst).pow 2).matrix_trace
  fun_prop

abbrev aux_au_O (d : ℕ) := (Fin d → ℂ) × ℝ
abbrev aux_au_Hist (d : ℕ) := Unit × (ℕ → (Unit ⊕ aux_au_O d))

def aux_au_outc : Unit ⊕ aux_au_O d → aux_au_O d := Sum.elim (fun _ => (0, 0)) id

theorem aux_au_outc_meas : Measurable (aux_au_outc (d := d)) :=
  Measurable.sumElim measurable_const measurable_id

def aux_au_vs (n : ℕ) (h : aux_au_Hist d) : Fin n → (Fin d → ℂ) := fun i => (aux_au_outc (h.2 i)).1
def aux_au_ys (n m : ℕ) (h : aux_au_Hist d) : Fin m → ℝ := fun j => (aux_au_outc (h.2 (n + j))).2

theorem aux_au_vs_meas (n : ℕ) : Measurable (aux_au_vs (d := d) n) :=
  measurable_pi_lambda _ (fun _ => measurable_fst.comp (aux_au_outc_meas.comp
    ((measurable_pi_apply _).comp measurable_snd)))

theorem aux_au_ys_meas (n m : ℕ) : Measurable (aux_au_ys (d := d) n m) :=
  measurable_pi_lambda _ (fun _ => measurable_snd.comp (aux_au_outc_meas.comp
    ((measurable_pi_apply _).comp measurable_snd)))

def aux_au_Bh (n : ℕ) (h : aux_au_Hist d) : {B : Op d // B.IsHermitian} :=
  ⟨prelim (aux_au_vs n h), aux_au_prelim_herm _⟩

theorem aux_au_Bh_meas (n : ℕ) : Measurable (aux_au_Bh (d := d) n) :=
  (aux_au_prelim_cont.measurable.comp (aux_au_vs_meas n)).subtype_mk

def aux_au_e1 : (Fin d → ℂ) → aux_au_O d := fun v => (v, 0)
def aux_au_e2 : ℝ → aux_au_O d := fun y => (0, y)
theorem aux_au_e1_meas : Measurable (aux_au_e1 (d := d)) := measurable_id.prodMk measurable_const
theorem aux_au_e2_meas : Measurable (aux_au_e2 (d := d)) := measurable_const.prodMk measurable_id

def aux_au_meas (hd : 0 < d) (H : HaarBasis d) (n t : ℕ) (h : aux_au_Hist d) : POVM d (aux_au_O d) :=
  if t < n then aux_au_POVM_map (aux_au_unifPOVM hd H) aux_au_e1 aux_au_e1_meas
  else aux_au_POVM_map (aux_au_specPOVM (aux_au_Bh n h)) aux_au_e2 aux_au_e2_meas

theorem aux_au_meas_born (hd : 0 < d) (H : HaarBasis d) (n t : ℕ) (h : aux_au_Hist d) (ρ : State d) :
    (aux_au_meas hd H n t h).born ρ =
      if t < n then (uniformLaw H ρ.val).map aux_au_e1
      else (observableLaw ρ.val (prelim (aux_au_vs n h))).map aux_au_e2 := by
  unfold aux_au_meas
  split_ifs
  · rw [aux_au_POVM_map_born, aux_au_unifPOVM_born]
  · rw [aux_au_POVM_map_born, aux_au_specPOVM_born]; rfl

def aux_au_step (hd : 0 < d) (H : HaarBasis d) (n t : ℕ) :
    Kernel (State d × aux_au_Hist d) (aux_au_O d) :=
  ⟨fun p => (aux_au_meas hd H n t p.2).born p.1, by
    simp only [aux_au_meas_born]
    by_cases ht : t < n
    · simp only [ht, if_true]
      exact (Measure.measurable_map _ aux_au_e1_meas).comp
        ((aux_au_unifK hd H).measurable.comp measurable_fst)
    · simp only [ht, if_false]
      exact (Measure.measurable_map _ aux_au_e2_meas).comp
        (aux_au_obs_meas.comp (measurable_fst.prodMk ((aux_au_Bh_meas n).comp measurable_snd)))⟩

instance aux_au_step_markov (hd : 0 < d) (H : HaarBasis d) (n t : ℕ) :
    IsMarkovKernel (aux_au_step hd H n t) :=
  ⟨fun p => by
    have := (aux_au_meas hd H n t p.2).markov
    exact this.isProbabilityMeasure p.1⟩

def aux_au_P (hd : 0 < d) (H : HaarBasis d) (n m : ℕ) : Protocol d where
  Seed := Unit
  Outcome := aux_au_O d
  seedMS := inferInstance
  outcomeMS := inferInstance
  seedLaw := Measure.dirac ()
  seed_probability := inferInstance
  measurement := aux_au_meas hd H n
  step := aux_au_step hd H n
  step_markov t := aux_au_step_markov hd H n t
  step_eq _ _ _ := rfl
  output h := adaptiveEstimate (aux_au_vs n h, aux_au_ys n m h)
  measurable_output := aux_au_est_cont.measurable.comp ((aux_au_vs_meas n).prodMk (aux_au_ys_meas n m))

/-! ## Transcript law of the adaptive protocol -/

theorem aux_au_lintegral_pi_snoc {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : ℕ) (F : (Fin (s+1) → α) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, ∫⁻ a, F (Fin.snoc y a) ∂μ ∂(Measure.pi fun _ : Fin s => μ) =
      ∫⁻ z, F z ∂(Measure.pi fun _ : Fin (s+1) => μ) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (s+1) => μ) (Fin.last s)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => α) (Fin.last s)
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding F]
  rw [lintegral_prod (fun p => F (e.symm p)) (hF.comp e.symm.measurable).aemeasurable]
  have hm : AEMeasurable (Function.uncurry fun (x : α) (y : Fin s → α) => F (e.symm (x, y)))
      (μ.prod (Measure.pi fun _ : Fin s => μ)) := (hF.comp e.symm.measurable).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr (fun y => lintegral_congr (fun a => ?_))
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']

def aux_au_upd (t : ℕ) (h : aux_au_Hist d) (o : aux_au_O d) : aux_au_Hist d :=
  (h.1, fun i => if i = t then Sum.inr o else h.2 i)

theorem aux_au_upd_meas (t : ℕ) : Measurable (fun p : aux_au_Hist d × aux_au_O d => aux_au_upd t p.1 p.2) := by
  unfold aux_au_upd
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i = t
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

section transcript
variable (hd : 0 < d) (H : HaarBasis d) (n m : ℕ) (ρ : State d)

abbrev aux_au_T (t : ℕ) : Measure (aux_au_Hist d) := transcriptLaw (aux_au_P hd H n m) ρ t

theorem aux_au_T_succ (t : ℕ) (g : aux_au_Hist d → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂aux_au_T hd H n m ρ (t+1) =
      ∫⁻ h, ∫⁻ o, g (aux_au_upd t h o) ∂(aux_au_step hd H n t (ρ, h)) ∂aux_au_T hd H n m ρ t := by
  have hK : Measurable (fun h : aux_au_Hist d =>
      (aux_au_step hd H n t (ρ, h)).map (fun o => aux_au_upd t h o)) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have : (fun h : aux_au_Hist d => (aux_au_step hd H n t (ρ, h)).map (fun o => aux_au_upd t h o) s) =
        fun h => ∫⁻ o, s.indicator 1 (aux_au_upd t h o) ∂(aux_au_step hd H n t (ρ, h)) := by
      funext h
      have hu : Measurable (fun o => aux_au_upd t h o) := (aux_au_upd_meas t).comp measurable_prodMk_left
      rw [Measure.map_apply hu hs, ← lintegral_indicator_one (hu hs)]
      rfl
    rw [this]
    exact Measurable.lintegral_kernel_prod_right'' (a := ρ)
      ((measurable_one.indicator hs).comp (aux_au_upd_meas t))
  show ∫⁻ x, g x ∂(aux_au_T hd H n m ρ t).bind
      (fun h => (aux_au_step hd H n t (ρ, h)).map (fun o => aux_au_upd t h o)) = _
  rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable]
  refine lintegral_congr (fun h => ?_)
  have hu : Measurable (fun o => aux_au_upd t h o) := (aux_au_upd_meas t).comp measurable_prodMk_left
  rw [lintegral_map hg hu]

theorem aux_au_G_meas (t : ℕ) (g : aux_au_Hist d → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun h => ∫⁻ o, g (aux_au_upd t h o) ∂(aux_au_step hd H n t (ρ, h))) :=
  Measurable.lintegral_kernel_prod_right'' (a := ρ) (hg.comp (aux_au_upd_meas t))

end transcript

def aux_au_code1 (t : ℕ) (w : Fin t → (Fin d → ℂ)) : aux_au_Hist d :=
  ((), fun i => if hi : i < t then Sum.inr (w ⟨i, hi⟩, 0) else Sum.inl ())

def aux_au_code2 (n s : ℕ) (v : Fin n → (Fin d → ℂ)) (y : Fin s → ℝ) : aux_au_Hist d :=
  ((), fun i => if hi : i < n then Sum.inr (v ⟨i, hi⟩, 0)
    else if hs : i - n < s then Sum.inr (0, y ⟨i - n, hs⟩) else Sum.inl ())

theorem aux_au_code1_meas (t : ℕ) : Measurable (aux_au_code1 (d := d) t) := by
  refine measurable_const.prodMk (measurable_pi_lambda _ (fun i => ?_))
  by_cases hi : i < t
  · simp only [hi, dif_pos]
    exact measurable_inr.comp ((measurable_pi_apply _).prodMk measurable_const)
  · simp only [hi, dif_neg, not_false_eq_true]; exact measurable_const

theorem aux_au_code2_meas (n s : ℕ) (v : Fin n → (Fin d → ℂ)) :
    Measurable (aux_au_code2 n s v) := by
  refine measurable_const.prodMk (measurable_pi_lambda _ (fun i => ?_))
  by_cases hi : i < n
  · simp only [hi, dif_pos]; exact measurable_const
  · simp only [hi, dif_neg, not_false_eq_true]
    by_cases hs : i - n < s
    · simp only [hs, dif_pos]
      exact measurable_inr.comp (measurable_const.prodMk (measurable_pi_apply _))
    · simp only [hs, dif_neg, not_false_eq_true]; exact measurable_const

theorem aux_au_upd_code1 (t : ℕ) (w : Fin t → (Fin d → ℂ)) (a : Fin d → ℂ) :
    aux_au_upd t (aux_au_code1 t w) (aux_au_e1 a) = aux_au_code1 (t+1) (Fin.snoc w a) := by
  unfold aux_au_upd aux_au_code1 aux_au_e1
  refine Prod.ext rfl (funext (fun i => ?_))
  simp only
  by_cases hit : i = t
  · subst hit; simp [Fin.snoc]
  · by_cases hi : i < t
    · simp [hit, hi, Fin.snoc, show i < t + 1 by omega]
    · simp [hit, hi, show ¬ i < t + 1 by omega]

theorem aux_au_upd_code2 (n s : ℕ) (v : Fin n → (Fin d → ℂ)) (y : Fin s → ℝ) (b : ℝ) :
    aux_au_upd (n+s) (aux_au_code2 n s v y) (aux_au_e2 b) = aux_au_code2 n (s+1) v (Fin.snoc y b) := by
  unfold aux_au_upd aux_au_code2 aux_au_e2
  refine Prod.ext rfl (funext (fun i => ?_))
  simp only
  by_cases hit : i = n + s
  · subst hit; simp [Fin.snoc]
  · by_cases hi : i < n
    · simp [hit, hi]
    · by_cases hs : i - n < s
      · simp [hit, hi, hs, Fin.snoc, show i - n < s + 1 by omega]
      · simp [hit, hi, hs, show ¬ i - n < s + 1 by omega]

theorem aux_au_code2_zero (n : ℕ) (v : Fin n → (Fin d → ℂ)) (y : Fin 0 → ℝ) :
    aux_au_code2 n 0 v y = aux_au_code1 n v := by
  unfold aux_au_code2 aux_au_code1
  refine Prod.ext rfl (funext (fun i => ?_))
  by_cases hi : i < n <;> simp [hi]

theorem aux_au_vs_code2 (n s : ℕ) (v : Fin n → (Fin d → ℂ)) (y : Fin s → ℝ) :
    aux_au_vs n (aux_au_code2 n s v y) = v := by
  funext i
  simp [aux_au_vs, aux_au_code2, aux_au_outc, i.2]

theorem aux_au_ys_code2 (n m : ℕ) (v : Fin n → (Fin d → ℂ)) (y : Fin m → ℝ) :
    aux_au_ys n m (aux_au_code2 n m v y) = y := by
  funext j
  simp [aux_au_ys, aux_au_code2, aux_au_outc, j.2]

section claims
variable (hd : 0 < d) (H : HaarBasis d) (n m : ℕ) (ρ : State d)

omit n m in
include hd in
theorem aux_au_unif_prob : IsProbabilityMeasure (uniformLaw H ρ.val) :=
  (inferInstance : IsMarkovKernel (aux_au_unifK hd H)).isProbabilityMeasure ρ

theorem aux_au_step_apply (t : ℕ) (h : aux_au_Hist d) :
    aux_au_step hd H n t (ρ, h) = if t < n then (uniformLaw H ρ.val).map aux_au_e1
      else (observableLaw ρ.val (prelim (aux_au_vs n h))).map aux_au_e2 :=
  aux_au_meas_born hd H n t h ρ

theorem aux_au_claim1 : ∀ t, t ≤ n → ∀ g : aux_au_Hist d → ℝ≥0∞, Measurable g →
    ∫⁻ x, g x ∂aux_au_T hd H n m ρ t =
      ∫⁻ w, g (aux_au_code1 t w) ∂(Measure.pi fun _ : Fin t => uniformLaw H ρ.val) := by
  have := aux_au_unif_prob hd H ρ
  intro t
  induction t with
  | zero =>
    intro _ g hg
    rw [Measure.pi_of_empty (x := fun i => i.elim0),
      lintegral_dirac' (f := fun w => g (aux_au_code1 0 w)) _ (hg.comp (aux_au_code1_meas 0))]
    show ∫⁻ x, g x ∂(Measure.dirac ()).map (fun r => (r, fun _ => (Sum.inl () : Unit ⊕ aux_au_O d))) = _
    rw [lintegral_map hg (measurable_id.prodMk measurable_const), lintegral_dirac]
    congr 1
  | succ t ih =>
    intro ht g hg
    rw [aux_au_T_succ _ _ _ _ _ _ _ hg, ih (by omega) _ (aux_au_G_meas hd H n ρ t g hg)]
    rw [← aux_au_lintegral_pi_snoc _ t (fun z => g (aux_au_code1 (t+1) z)) (hg.comp (aux_au_code1_meas (t+1)))]
    refine lintegral_congr (fun w => ?_)
    have hu : Measurable (fun o => g (aux_au_upd t (aux_au_code1 t w) o)) :=
      hg.comp ((aux_au_upd_meas t).comp measurable_prodMk_left)
    rw [aux_au_step_apply, if_pos (by omega), lintegral_map hu aux_au_e1_meas]
    simp only [aux_au_upd_code1]

theorem aux_au_claim2 : ∀ s, s ≤ m → ∀ g : aux_au_Hist d → ℝ≥0∞, Measurable g →
    ∫⁻ x, g x ∂aux_au_T hd H n m ρ (n + s) =
      ∫⁻ v, ∫⁻ y, g (aux_au_code2 n s v y)
        ∂(Measure.pi fun _ : Fin s => observableLaw ρ.val (prelim v))
        ∂(Measure.pi fun _ : Fin n => uniformLaw H ρ.val) := by
  intro s
  induction s with
  | zero =>
    intro _ g hg
    rw [Nat.add_zero, aux_au_claim1 hd H n m ρ n le_rfl g hg]
    refine lintegral_congr (fun v => ?_)
    rw [Measure.pi_of_empty (x := fun i => i.elim0),
      lintegral_dirac' (f := fun y => g (aux_au_code2 n 0 v y)) _ (hg.comp (aux_au_code2_meas n 0 v)),
      aux_au_code2_zero]
  | succ s ih =>
    intro hs g hg
    rw [show n + (s+1) = (n+s)+1 from rfl, aux_au_T_succ _ _ _ _ _ _ _ hg,
      ih (by omega) _ (aux_au_G_meas hd H n ρ (n+s) g hg)]
    refine lintegral_congr (fun v => ?_)
    have := aux_au_obs_prob ρ (prelim v) (aux_au_prelim_herm v)
    rw [← aux_au_lintegral_pi_snoc _ s (fun z => g (aux_au_code2 n (s+1) v z))
      (hg.comp (aux_au_code2_meas n (s+1) v))]
    refine lintegral_congr (fun y => ?_)
    have hu : Measurable (fun o => g (aux_au_upd (n+s) (aux_au_code2 n s v y) o)) :=
      hg.comp ((aux_au_upd_meas (n+s)).comp measurable_prodMk_left)
    rw [aux_au_step_apply, if_neg (by omega), aux_au_vs_code2, lintegral_map hu aux_au_e2_meas]
    simp only [aux_au_upd_code2]

end claims
theorem aux_au_powerSum_conj (V : Op d) (hV : V * star V = 1) (f : Fin d → ℝ) (k : ℕ) :
    powerSum (V * diagonal (fun i => (f i : ℂ)) * star V) k = ∑ i, f i ^ k := by
  have hV' : star V * V = 1 := by
    exact mul_eq_one_comm.mp hV
  have hpow : ∀ n : ℕ, (V * diagonal (fun i => (f i : ℂ)) * star V) ^ n =
      V * diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * star V := by
    intro n
    induction n with
    | zero => simp [hV]
    | succ n ih =>
      rw [pow_succ, ih]
      calc V * diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * star V * (V * diagonal (fun i => (f i : ℂ)) * star V)
          = V * (diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * (star V * V) * diagonal (fun i => (f i : ℂ))) * star V := by
            simp only [Matrix.mul_assoc]
        _ = V * diagonal (fun i => ((f i ^ (n+1) : ℝ) : ℂ)) * star V := by
            rw [hV', Matrix.mul_one, diagonal_mul_diagonal]
            congr 3; funext i; push_cast; ring
  unfold powerSum
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul, trace_diagonal]
  simp only [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_; exact Complex.ofReal_re _

theorem aux_au_spectral (ρ : State d) :
    ∃ V : Op d, V * star V = 1 ∧ ∃ l : Fin d → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      ρ.val = V * diagonal (fun i => (l i : ℂ)) * star V := by
  have hH : ρ.val.IsHermitian := ρ.2.1.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Op d), ?_, hH.eigenvalues, ρ.2.1.eigenvalues_nonneg, ?_, ?_⟩
  · exact Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  · have h1 := hH.trace_eq_sum_eigenvalues
    rw [ρ.2.2] at h1
    have := congrArg Complex.re h1
    simpa [Complex.re_sum] using this.symm
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

theorem aux_au_P_facts (hd : 0 < d) (ρ : State d) :
    1 / (d:ℝ) ≤ powerSum ρ.val 2 ∧
      powerSum ρ.val 3 ≤ powerSum ρ.val 2 * Real.sqrt (powerSum ρ.val 2) := by
  obtain ⟨V, hV, l, hl0, hl1, hρ⟩ := aux_au_spectral ρ
  rw [hρ, aux_au_powerSum_conj V hV, aux_au_powerSum_conj V hV]
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := l)
    rw [hl1] at this
    simp only [Finset.card_univ, Fintype.card_fin, one_pow] at this
    rw [div_le_iff₀ hdpos]; linarith
  · have hle : ∀ i, l i ≤ Real.sqrt (∑ j, l j ^ 2) := by
      intro i
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (f := fun j => l j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := hle i
    have h0 := hl0 i
    calc l i ^ 3 = l i ^ 2 * l i := by ring
      _ ≤ l i ^ 2 * Real.sqrt (∑ j, l j ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)

theorem aux_au_cheb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : MemLp X 2 μ) (hXm : Measurable X) (c : ℝ) (hc : 0 < c)
    (hvar : variance X μ / c^2 ≤ 1/3) :
    ENNReal.ofReal (2/3) ≤ μ {a | |X a - ∫ x, X x ∂μ| ≤ c} := by
  set E := {a | |X a - ∫ x, X x ∂μ| ≤ c} with hE
  have hEm : MeasurableSet E := measurableSet_le ((hXm.sub_const _).abs) measurable_const
  have hsub : Eᶜ ⊆ {a | c ≤ |X a - ∫ x, X x ∂μ|} := by
    intro a ha
    simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ha
    exact le_of_lt ha
  have h1 : μ Eᶜ ≤ ENNReal.ofReal (1/3) :=
    (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hX hc).trans (ENNReal.ofReal_le_ofReal hvar))
  have h2 : μ E = 1 - μ Eᶜ := by
    rw [prob_compl_eq_one_sub hEm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [h2]
  have h3 : ENNReal.ofReal (2/3) = 1 - ENNReal.ofReal (1/3) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [h3]
  exact tsub_le_tsub_left h1 1

/-- the variance arithmetic of Theorem 4.1 -/
theorem aux_au_arith (D ε P2 P3 n m : ℝ) (hD : 1 ≤ D) (hε : 0 < ε) (hP2 : 1 / D ≤ P2)
    (hP3 : P3 ≤ P2 * Real.sqrt P2) (hn : 24 * D^2 / ε ≤ n) (hm1 : 24 * (Real.sqrt D / ε^2) ≤ m)
    (hm2 : 24 * (D / ε) ≤ m) :
    (24*D^2/n^2 + 4*P3/m + 8*D/(m*n)) / (ε * P2)^2 ≤ 1/3 := by
  have hD0 : 0 < D := by linarith
  have hP20 : 0 < P2 := lt_of_lt_of_le (by positivity) hP2
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm2
  have hx : 0 < (ε * P2)^2 := by positivity
  have hDP : 1 ≤ D * P2 := by rw [div_le_iff₀ hD0] at hP2; linarith
  have hDP2 : 1 ≤ D^2 * P2^2 := by nlinarith
  -- term a
  have ha : 24*D^2/n^2 ≤ (24/576) * (ε * P2)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have hn' : 24 * D^2 ≤ n * ε := by rw [div_le_iff₀ hε] at hn; linarith
    have : (24 * D^2)^2 ≤ (n * ε)^2 := by nlinarith
    nlinarith
  -- term c
  have hc : 8*D/(m*n) ≤ (8/576) * (ε * P2)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have hn' : 24 * D^2 ≤ n * ε := by rw [div_le_iff₀ hε] at hn; linarith
    have hm' : 24 * D ≤ m * ε := by rw [mul_div_assoc', div_le_iff₀ hε] at hm2; linarith
    have : (24 * D) * (24 * D^2) ≤ (m * ε) * (n * ε) :=
      mul_le_mul hm' hn' (by positivity) (by positivity)
    nlinarith
  -- term b
  have hb : 4*P3/m ≤ (4/24) * (ε * P2)^2 := by
    rw [div_le_iff₀ hm0]
    have hs0 : 0 < Real.sqrt P2 := Real.sqrt_pos.mpr hP20
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
    have hm' : 24 * Real.sqrt D ≤ m * ε^2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)] at hm1; linarith
    have hsq : 1 ≤ Real.sqrt D * Real.sqrt P2 := by
      rw [← Real.sqrt_mul hD0.le]
      exact Real.one_le_sqrt.mpr hDP
    -- 4 P3 ≤ 4 P2 √P2 ≤ (1/6) ε² P2² m
    have key : 24 * Real.sqrt P2 ≤ m * ε^2 * P2 := by
      have : 24 * Real.sqrt P2 ≤ 24 * Real.sqrt D * P2 := by
        have hP2sq : Real.sqrt P2 * Real.sqrt P2 = P2 := Real.mul_self_sqrt hP20.le
        nlinarith
      nlinarith
    have : P2 * Real.sqrt P2 * 24 ≤ m * ε^2 * P2 * P2 := by nlinarith
    nlinarith
  rw [div_le_iff₀ hx]
  nlinarith

/-! ## Assembly -/

theorem aux_au_aemeas_of_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {κ : α → Measure β} (h : IsProbabilityMeasure (μ.bind κ)) : AEMeasurable κ μ := by
  by_contra hc
  have : μ.bind κ = 0 := by simp [Measure.bind, Measure.map_of_not_aemeasurable hc]
  exact IsProbabilityMeasure.ne_zero _ this

theorem aux_au_event (hd : 0 < d) (H : HaarBasis d) (n m : ℕ) (ρ : State d)
    (hκ : AEMeasurable (fun v => (Measure.pi (fun _ : Fin m => observableLaw ρ.val (prelim v))).map
      (fun y => (v, y))) (Measure.pi (fun _ : Fin n => uniformLaw H ρ.val)))
    (S : Set ((Fin n → (Fin d → ℂ)) × (Fin m → ℝ))) (hS : MeasurableSet S) :
    transcriptLaw (aux_au_P hd H n m) ρ (n+m) {h | (aux_au_vs n h, aux_au_ys n m h) ∈ S} =
      adaptiveLaw H ρ.val n m S := by
  have hΦ : Measurable (fun h : aux_au_Hist d => (aux_au_vs n h, aux_au_ys n m h)) :=
    (aux_au_vs_meas n).prodMk (aux_au_ys_meas n m)
  have hE : MeasurableSet {h : aux_au_Hist d | (aux_au_vs n h, aux_au_ys n m h) ∈ S} := hΦ hS
  show aux_au_T hd H n m ρ (n+m) {h : aux_au_Hist d | (aux_au_vs n h, aux_au_ys n m h) ∈ S} = _
  rw [← lintegral_indicator_one hE]
  rw [aux_au_claim2 hd H n m ρ m le_rfl _ (measurable_one.indicator hE)]
  rw [adaptiveLaw, Measure.bind_apply hS hκ]
  refine lintegral_congr (fun v => ?_)
  rw [Measure.map_apply measurable_prodMk_left hS, ← lintegral_indicator_one (measurable_prodMk_left hS)]
  refine lintegral_congr (fun y => ?_)
  have h1 : (aux_au_code2 n m v y ∈ {h : aux_au_Hist d | (aux_au_vs n h, aux_au_ys n m h) ∈ S}) ↔
      y ∈ Prod.mk v ⁻¹' S := by
    show (aux_au_vs n (aux_au_code2 n m v y), aux_au_ys n m (aux_au_code2 n m v y)) ∈ S ↔ (v, y) ∈ S
    rw [aux_au_vs_code2, aux_au_ys_code2]
  by_cases hy : y ∈ Prod.mk v ⁻¹' S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h1.mpr hy)]; rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (h1.mp h))]

def aux_au_trivP (hd : 0 < d) (H : HaarBasis d) : Protocol d :=
  { aux_au_P hd H 0 0 with output := fun _ => 0, measurable_output := measurable_const }

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε →
  ∃ (N : ℕ) (P : Protocol d), Succeeds P N ε ∧
    (N : ℝ) ≤ C * ((d : ℝ)^2/ε + Real.sqrt d/ε^2) := by
  refine ⟨50, by norm_num, fun d hd ε hε => ?_⟩
  obtain ⟨H⟩ := aux_au_haar_exists d
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hsD : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hD
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, aux_au_trivP hd H, fun ρ => ?_, by simp; positivity⟩
    have hP : 0 ≤ powerSum ρ.val 2 := le_trans (by positivity) (aux_au_P_facts hd ρ).1
    have : {h | |(aux_au_trivP hd H).output h - powerSum ρ.val 2| ≤ ε * powerSum ρ.val 2} = Set.univ := by
      ext h
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      show |(0:ℝ) - powerSum ρ.val 2| ≤ ε * powerSum ρ.val 2
      rw [zero_sub, abs_neg, abs_of_nonneg hP]
      nlinarith
    rw [this]
    have hprob : IsProbabilityMeasure (transcriptLaw (aux_au_trivP hd H) ρ 0) := by
      simp only [transcriptLaw]
      have := (aux_au_trivP hd H).seed_probability
      exact Measure.isProbabilityMeasure_map (Measurable.aemeasurable
        (measurable_id.prodMk measurable_const))
    rw [measure_univ]
    simp; norm_num
  · push Not at hε1
    set n := adaptiveFirstCount 24 d ε with hn
    set m := adaptiveSecondCount 24 d ε with hm
    have hnR : 24 * (d:ℝ)^2 / ε ≤ n := by rw [hn, adaptiveFirstCount]; exact Nat.le_ceil _
    have hmR : 24 * (Real.sqrt d / ε^2 + (d:ℝ) / ε) ≤ m := by
      rw [hm, adaptiveSecondCount]; exact Nat.le_ceil _
    have hn1 : 1 ≤ n := by
      have : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hnR
      exact_mod_cast this
    have hm1 : 1 ≤ m := by
      have : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hmR
      exact_mod_cast this
    refine ⟨n + m, aux_au_P hd H n m, fun ρ => ?_, ?_⟩
    · obtain ⟨hprob, hL2, hmean, hvar⟩ := adaptive_variance hd hn1 hm1 H ρ
      have hκ := aux_au_aemeas_of_bind hprob
      obtain ⟨hP2, hP3⟩ := aux_au_P_facts hd ρ
      have hP20 : 0 < powerSum ρ.val 2 := lt_of_lt_of_le (by positivity) hP2
      set S := {a : (Fin n → (Fin d → ℂ)) × (Fin m → ℝ) |
        |adaptiveEstimate a - powerSum ρ.val 2| ≤ ε * powerSum ρ.val 2} with hSdef
      have hSm : MeasurableSet S :=
        measurableSet_le ((aux_au_est_cont.measurable.sub_const _).abs) measurable_const
      have := aux_au_event hd H n m ρ hκ S hSm
      show _ ≤ transcriptLaw (aux_au_P hd H n m) ρ (n+m)
        {h | (aux_au_vs n h, aux_au_ys n m h) ∈ S}
      rw [this]
      have hc := aux_au_cheb (adaptiveLaw H ρ.val n m) _ hL2 aux_au_est_cont.measurable
        (ε * powerSum ρ.val 2) (by positivity) ?_
      · rw [hmean] at hc; exact hc
      · refine le_trans (div_le_div_of_nonneg_right hvar (by positivity)) ?_
        refine aux_au_arith d ε _ _ n m hD hε hP2 hP3 hnR ?_ ?_
        · have : 0 ≤ 24 * ((d:ℝ) / ε) := by positivity
          linarith
        · have : 0 ≤ 24 * (Real.sqrt d / ε^2) := by positivity
          linarith
    · have hn2 : (n:ℝ) ≤ 24 * (d:ℝ)^2 / ε + 1 := by
        rw [hn, adaptiveFirstCount]; exact (Nat.ceil_lt_add_one (by positivity)).le
      have hm2 : (m:ℝ) ≤ 24 * (Real.sqrt d / ε^2 + (d:ℝ) / ε) + 1 := by
        rw [hm, adaptiveSecondCount]; exact (Nat.ceil_lt_add_one (by positivity)).le
      have h1 : 1 ≤ (d:ℝ)^2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      have h2 : (d:ℝ) / ε ≤ (d:ℝ)^2 / ε := by
        apply div_le_div_of_nonneg_right _ hε.le; nlinarith
      have h3 : 0 ≤ Real.sqrt d / ε^2 := by positivity
      have e1 : 24 * (d:ℝ)^2 / ε = 24 * ((d:ℝ)^2 / ε) := by ring
      rw [e1] at hn2
      push_cast
      linarith
