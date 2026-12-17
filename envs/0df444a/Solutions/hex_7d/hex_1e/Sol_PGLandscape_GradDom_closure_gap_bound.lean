-- Prove2me | solution 1 for PGLandscape.GradDom.closure_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T19:26:44.923826+00:00
-- url     : https://prove2.me/submissions/01c3f785-c045-43df-9b21-c12890d944a9

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP
import Definitions.hex_f8.hex_db.Def_PGLandscape_Closure_Conditions
set_option autoImplicit false
namespace PGLandscape.GradDom

open MeasureTheory ProbabilityTheory PGLandscape.Closure

section p1
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

theorem step_apply (M : MDP S A) (π : MPolicy S A) (s : S) :
    stepKernel M π s = M.P (s, π.1 s) := by
  unfold stepKernel; rw [Kernel.comap_apply]

instance step_markov (M : MDP S A) (π : MPolicy S A) : IsMarkovKernel (stepKernel M π) := by
  unfold stepKernel; infer_instance

theorem iter_markov (M : MDP S A) (π : MPolicy S A) (t : ℕ) : IsMarkovKernel (iterKernel M π t) := by
  induction t with
  | zero => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel S S))
  | succ t ih =>
    have := ih
    exact (inferInstance : IsMarkovKernel (stepKernel M π ∘ₖ iterKernel M π t))

theorem iter_zero_apply (M : MDP S A) (π : MPolicy S A) (s : S) :
    iterKernel M π 0 s = Measure.dirac s := by
  simp [iterKernel, Kernel.id_apply]

theorem iter_comm (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    iterKernel M π t ∘ₖ stepKernel M π = stepKernel M π ∘ₖ iterKernel M π t := by
  induction t with
  | zero => simp [iterKernel]
  | succ t ih =>
    have e : iterKernel M π (t + 1) = stepKernel M π ∘ₖ iterKernel M π t := rfl
    rw [e, Kernel.comp_assoc, ih]

theorem iter_succ_first (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    iterKernel M π (t + 1) = iterKernel M π t ∘ₖ stepKernel M π := by
  rw [iter_comm]; rfl

theorem bdd_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall (fun x => by simpa using hB x))

theorem int_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (B : ℝ) (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Filter.Eventually.of_forall (fun x => by simpa using hB x))
  simpa using this

theorem kint_meas (κ : Kernel S S) [IsFiniteKernel κ] {f : S → ℝ} (hf : Measurable f) :
    Measurable (fun s => ∫ x, f x ∂κ s) :=
  (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem tsum_int_swap {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (F : ℕ → α → ℝ) (hm : ∀ t, Measurable (F t)) (c : ℕ → ℝ) (hc : Summable c)
    (hb : ∀ t x, |F t x| ≤ c t) :
    ∫ x, ∑' t, F t x ∂μ = ∑' t, ∫ x, F t x ∂μ := by
  symm
  refine integral_tsum_of_summable_integral_norm (fun t => bdd_integrable μ (hm t) (c t) (hb t)) ?_
  refine Summable.of_nonneg_of_le (fun t => integral_nonneg (fun x => norm_nonneg _)) (fun t => ?_) hc
  have := int_abs_le μ (f := fun x => ‖F t x‖) (c t) (fun x => by simpa using hb t x)
  exact (le_abs_self _).trans this

theorem g_meas (M : MDP S A) (π : MPolicy S A) : Measurable (fun s => M.g (s, π.1 s)) :=
  M.g_measurable.comp (measurable_id.prodMk π.2)

theorem geom_summable (M : MDP S A) (C : ℝ) : Summable (fun t : ℕ => C * M.γ ^ t) :=
  (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left _

theorem phi_bound (M : MDP S A) (π : MPolicy S A) (C : ℝ) (hC : ∀ p, |M.g p| ≤ C) (t : ℕ) (s : S) :
    |∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| ≤ C := by
  have := iter_markov M π t
  exact int_abs_le _ C (fun x => hC _)

theorem F_bound (M : MDP S A) (π : MPolicy S A) (C : ℝ) (hC : ∀ p, |M.g p| ≤ C) (t : ℕ) (s : S) :
    |M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| ≤ C * M.γ ^ t := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg M.γ_pos.le t), mul_comm]
  exact mul_le_mul_of_nonneg_right (phi_bound M π C hC t s) (pow_nonneg M.γ_pos.le t)

theorem F_meas (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    Measurable (fun s => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) := by
  have := iter_markov M π t
  exact (kint_meas (iterKernel M π t) (g_meas M π)).const_mul _

theorem ctg_eq_tsum (M : MDP S A) (π : MPolicy S A) (s : S) :
    costToGo M π s = ∑' t : ℕ, M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s) := rfl

theorem ctg_hasSum (M : MDP S A) (π : MPolicy S A) (s : S) :
    HasSum (fun t : ℕ => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) (costToGo M π s) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  exact (Summable.of_norm_bounded (g := fun t : ℕ => C * M.γ ^ t) (geom_summable M C)
    (fun t => by rw [Real.norm_eq_abs]; exact F_bound M π C hC t s)).hasSum

theorem ctg_meas (M : MDP S A) (π : MPolicy S A) : Measurable (costToGo M π) := by
  have : Measurable (fun s => ∑' t : ℕ, M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) := by
    refine measurable_of_tendsto_metrizable (f := fun n s => ∑ t ∈ Finset.range n,
      M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) (fun n => ?_) ?_
    · exact Finset.measurable_sum _ (fun t _ => F_meas M π t)
    · rw [tendsto_pi_nhds]; intro s; exact (ctg_hasSum M π s).tendsto_sum_nat
  exact this

theorem ctg_bdd (M : MDP S A) (π : MPolicy S A) : ∃ B : ℝ, ∀ s, |costToGo M π s| ≤ B := by
  obtain ⟨C, hC⟩ := M.g_bounded
  refine ⟨∑' t : ℕ, C * M.γ ^ t, fun s => ?_⟩
  have := tsum_of_norm_bounded (f := fun t : ℕ => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s))
    (geom_summable M C).hasSum
    (fun t => by rw [Real.norm_eq_abs]; exact F_bound M π C hC t s)
  rw [← ctg_eq_tsum, Real.norm_eq_abs] at this
  exact this

theorem bellman_eq (M : MDP S A) (π : MPolicy S A) (s : S) :
    costToGo M π s = bellmanPi M π.1 (costToGo M π) s := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hγ := M.γ_pos
  set φ : ℕ → S → ℝ := fun t s => ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s) with hφ
  have hsum : Summable (fun t : ℕ => M.γ ^ t * φ t s) := (ctg_hasSum M π s).summable
  have h1 : costToGo M π s = M.γ ^ 0 * φ 0 s + ∑' t : ℕ, M.γ ^ (t + 1) * φ (t + 1) s :=
    hsum.tsum_eq_zero_add
  have h0 : φ 0 s = M.g (s, π.1 s) := by
    simp only [hφ, iter_zero_apply]
    exact integral_dirac' _ _ (g_meas M π).stronglyMeasurable
  have h2 : ∀ t, φ (t + 1) s = ∫ s', φ t s' ∂(stepKernel M π s) := by
    intro t
    have := iter_markov M π t
    simp only [hφ]
    rw [iter_succ_first]
    exact Kernel.integral_comp (bdd_integrable _ (g_meas M π) C (fun x => hC _))
  have hφm : ∀ t, Measurable (φ t) := fun t => by
    have := iter_markov M π t
    exact kint_meas (iterKernel M π t) (g_meas M π)
  have h3 : ∑' t : ℕ, M.γ ^ (t + 1) * φ (t + 1) s
      = M.γ * ∫ s', costToGo M π s' ∂(stepKernel M π s) := by
    have e : ∀ s', costToGo M π s' = ∑' t : ℕ, M.γ ^ t * φ t s' := fun s' => rfl
    simp_rw [e]
    rw [tsum_int_swap (stepKernel M π s) (fun t s' => M.γ ^ t * φ t s')
      (fun t => (hφm t).const_mul _) (fun t => C * M.γ ^ t) (geom_summable M C)
      (fun t x => F_bound M π C hC t x)]
    rw [← tsum_mul_left]
    refine tsum_congr (fun t => ?_)
    rw [h2, integral_const_mul]; ring
  rw [h1, h3, h0]
  unfold bellmanPi
  rw [step_apply]; simp

theorem bind_integral (ρ : Measure S) [IsProbabilityMeasure ρ] (κ : Kernel S S) [IsMarkovKernel κ]
    {f : S → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂(ρ.bind κ) = ∫ s, ∫ x, f x ∂κ s ∂ρ := by
  have h1 : ρ.bind κ = (ρ ⊗ₘ κ).snd := (Measure.snd_compProd ρ κ).symm
  rw [h1, Measure.snd, integral_map measurable_snd.aemeasurable (hf.aestronglyMeasurable)]
  exact Measure.integral_compProd (f := fun p : S × S => f p.2)
    (bdd_integrable _ (hf.comp measurable_snd) B (fun x => hB _))

theorem occ_prob (M : MDP S A) (π : MPolicy S A) : IsProbabilityMeasure (occupancy M π) := by
  constructor
  have hb : ∀ t : ℕ, (M.ρ.bind (iterKernel M π t)) Set.univ = 1 := by
    intro t
    have := iter_markov M π t
    have : IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) :=
      inferInstanceAs (IsProbabilityMeasure (iterKernel M π t ∘ₘ M.ρ))
    exact measure_univ
  unfold occupancy
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, hb, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (by linarith [M.γ_lt_one]) (pow_nonneg M.γ_pos.le t))
    ((summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left _)]
  rw [tsum_mul_left, tsum_geometric_of_lt_one M.γ_pos.le M.γ_lt_one]
  have : (1 - M.γ) * (1 - M.γ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [M.γ_lt_one])
  rw [this]; simp

theorem Ff_bound (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (B : ℝ) (hB : ∀ x, |f x| ≤ B) (t : ℕ) (s : S) :
    |M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s)| ≤ B * M.γ ^ t := by
  have := iter_markov M π t
  rw [abs_mul, abs_of_nonneg (pow_nonneg M.γ_pos.le t), mul_comm]
  exact mul_le_mul_of_nonneg_right (int_abs_le _ B hB) (pow_nonneg M.γ_pos.le t)

theorem Ff_meas (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (hf : Measurable f) (t : ℕ) :
    Measurable (fun s => M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s)) := by
  have := iter_markov M π t
  exact (kint_meas (iterKernel M π t) hf).const_mul _

theorem occ_integral (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (hf : Measurable f) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂(occupancy M π) =
      (1 - M.γ) * ∫ s, ∑' t : ℕ, M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s) ∂M.ρ := by
  have := occ_prob M π
  have hint : Integrable f (occupancy M π) := bdd_integrable _ hf B hB
  have hg : (0 : ℝ) ≤ 1 - M.γ := by linarith [M.γ_lt_one]
  unfold occupancy at hint ⊢
  rw [integral_sum_measure hint]
  have e : ∀ t : ℕ, ∫ x, f x ∂(ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) • M.ρ.bind (iterKernel M π t))
      = (1 - M.γ) * ∫ s, M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s) ∂M.ρ := by
    intro t
    have := iter_markov M π t
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hg (pow_nonneg M.γ_pos.le t)),
      bind_integral M.ρ (iterKernel M π t) hf B hB, smul_eq_mul, integral_const_mul]
    ring
  simp_rw [e]
  rw [tsum_mul_left]
  congr 1
  exact (tsum_int_swap M.ρ (fun t s => M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s))
    (fun t => Ff_meas M π hf t) (fun t => B * M.γ ^ t) (geom_summable M B)
    (fun t s => Ff_bound M π B hB t s)).symm

theorem pJ_meas (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJ : Measurable J) :
    Measurable (fun s => ∫ s', J s' ∂(M.P (s, π.1 s))) := by
  have := kint_meas (stepKernel M π) hJ
  simpa [step_apply] using this

theorem pJ_bound (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (B : ℝ) (hB : ∀ x, |J x| ≤ B) (s : S) :
    |∫ s', J s' ∂(M.P (s, π.1 s))| ≤ B := by
  have := step_markov M π
  have h := int_abs_le (stepKernel M π s) B hB
  simpa [step_apply] using h

theorem bpi_meas (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJ : Measurable J) :
    Measurable (bellmanPi M π.1 J) :=
  (g_meas M π).add ((pJ_meas M π hJ).const_mul _)

theorem bpi_bound (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (B C : ℝ) (hB : ∀ x, |J x| ≤ B)
    (hC : ∀ p, |M.g p| ≤ C) (s : S) : |bellmanPi M π.1 J s| ≤ C + M.γ * B := by
  unfold bellmanPi
  calc _ ≤ |M.g (s, π.1 s)| + |M.γ * ∫ s', J s' ∂(M.P (s, π.1 s))| := abs_add_le _ _
    _ ≤ C + M.γ * B := by
      rw [abs_mul, abs_of_pos M.γ_pos]
      exact add_le_add (hC _) (mul_le_mul_of_nonneg_left (pJ_bound M π B hB s) M.γ_pos.le)


theorem occ_ge (M : MDP S A) (π : MPolicy S A) :
    ENNReal.ofReal (1 - M.γ) • M.ρ ≤ occupancy M π := by
  unfold occupancy
  refine le_trans (le_of_eq ?_) (Measure.le_sum _ 0)
  simp [iterKernel]

theorem main {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (M : PGLandscape.Closure.MDP S A)
    (πstar : PGLandscape.Closure.MPolicy S A) (hopt : PGLandscape.Closure.IsOptimal M πstar) (hA1 : PGLandscape.Closure.Assumption1 M πstar)
    (hA2 : PGLandscape.Closure.Assumption2 M)
    {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (πθ : EuclideanSpace ℝ (Fin d) → PGLandscape.Closure.MPolicy S A)
    (hΘ : PGLandscape.Closure.IsPolicyClass M Θ πθ) (hC1 : PGLandscape.Closure.Condition1 M Θ πθ)
    (κ : ℝ) (hκ : 0 < κ) (hκb : PGLandscape.Closure.IsConcBound M Θ πθ πstar κ)
    (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ Θ) :
    ∃ θplus ∈ Θ, (∀ θ' ∈ Θ, PGLandscape.Closure.piObjective M πθ θ θplus ≤ PGLandscape.Closure.piObjective M πθ θ θ') ∧
      PGLandscape.Closure.loss M (πθ θ) - PGLandscape.Closure.loss M πstar ≤
        κ / (1 - M.γ) * (PGLandscape.Closure.piObjective M πθ θ θ - PGLandscape.Closure.piObjective M πθ θ θplus) := by
  obtain ⟨θp, hθp, hmin⟩ := hC1 θ hθ
  refine ⟨θp, hθp, fun θ' hθ' => hmin _ (hΘ.2 θ' hθ'), ?_⟩
  have hγ0 := M.γ_pos
  have hγ1 := M.γ_lt_one
  obtain ⟨C, hC⟩ := M.g_bounded
  set J := costToGo M (πθ θ) with hJdef
  set η := occupancy M (πθ θ) with hη
  haveI : IsProbabilityMeasure η := occ_prob M _
  have hJm : Measurable J := ctg_meas M _
  obtain ⟨BJ, hBJ⟩ := ctg_bdd M (πθ θ)
  obtain ⟨πT, hfeas, hT⟩ := hA2 J hJm ⟨BJ, hBJ⟩
  set W := bellmanPi M πT.1 J with hW
  have hWm : Measurable W := bpi_meas M πT hJm
  have hWb : ∀ s, |W s| ≤ C + M.γ * BJ := fun s => bpi_bound M πT BJ C hBJ hC s
  have hJeq : ∀ s, J s = bellmanPi M (πθ θ).1 J s := fun s => bellman_eq M (πθ θ) s
  have hWJ : ∀ s, W s ≤ J s := by
    intro s
    rw [hJeq s]
    exact hT s _ (hΘ.2 θ hθ s)
  have hopt_eq : ∀ s, bellmanOpt M J s = W s := by
    intro s
    unfold bellmanOpt
    haveI : Nonempty (M.As s) := (M.As_nonempty s).to_subtype
    apply le_antisymm
    · have hb : BddBelow (Set.range fun a : M.As s => M.g (s, a.1) + M.γ * ∫ s', J s' ∂(M.P (s, a.1))) :=
        ⟨W s, by rintro _ ⟨a, rfl⟩; exact hT s a.1 a.2⟩
      exact ciInf_le hb (⟨πT.1 s, hfeas s⟩ : M.As s)
    · exact le_ciInf (fun a => hT s a.1 a.2)
  have hDm : Measurable (fun s => J s - W s) := hJm.sub hWm
  have hDnn : ∀ s, 0 ≤ J s - W s := fun s => sub_nonneg.2 (hWJ s)
  have hDb : ∀ s, |J s - W s| ≤ BJ + (C + M.γ * BJ) := fun s =>
    (abs_sub _ _).trans (add_le_add (hBJ s) (hWb s))
  haveI : IsProbabilityMeasure M.ρ := inferInstance
  -- (d),(e)
  have hBθ : piObjective M πθ θ θ = ∫ s, J s ∂η := by
    unfold piObjective bellmanObj
    exact integral_congr_ae (Filter.Eventually.of_forall (fun s => (hJeq s).symm))
  have hBp : ∫ s, W s ∂η ≥ piObjective M πθ θ θp := hmin πT hfeas
  have hint1 : ∫ s, (J s - W s) ∂η = ∫ s, J s ∂η - ∫ s, W s ∂η :=
    integral_sub (bdd_integrable _ hJm BJ hBJ) (bdd_integrable _ hWm _ hWb)
  have hint2 : ∫ s, (J s - W s) ∂M.ρ = ∫ s, J s ∂M.ρ - ∫ s, W s ∂M.ρ :=
    integral_sub (bdd_integrable _ hJm BJ hBJ) (bdd_integrable _ hWm _ hWb)
  -- (f)
  have hf : ∫ s, (J s - W s) ∂(ENNReal.ofReal (1 - M.γ) • M.ρ) ≤ ∫ s, (J s - W s) ∂η :=
    integral_mono_measure (occ_ge M _) (Filter.Eventually.of_forall hDnn)
      (bdd_integrable _ hDm _ hDb)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith)] at hf
  simp only [smul_eq_mul] at hf
  -- (g)
  have hconc := hκb θ hθ
  have hfun : (fun s => |J s - bellmanOpt M J s|) = fun s => J s - W s := by
    funext s; rw [hopt_eq s]; exact abs_of_nonneg (hDnn s)
  rw [hfun] at hconc
  obtain ⟨B2, hB2⟩ := ctg_bdd M πstar
  have hJsm : Measurable (costToGo M πstar) := ctg_meas M _
  have hle : ∫ s, (J s - costToGo M πstar s) ∂M.ρ ≤ ∫ s, |J s - costToGo M πstar s| ∂M.ρ :=
    integral_mono (bdd_integrable _ (hJm.sub hJsm) _ (fun s => (abs_sub _ _).trans (add_le_add (hBJ s) (hB2 s))))
      ((bdd_integrable _ (hJm.sub hJsm) _ (fun s => (abs_sub _ _).trans (add_le_add (hBJ s) (hB2 s)))).abs)
      (fun s => le_abs_self _)
  have hsub : ∫ s, (J s - costToGo M πstar s) ∂M.ρ = ∫ s, J s ∂M.ρ - ∫ s, costToGo M πstar s ∂M.ρ :=
    integral_sub (bdd_integrable _ hJm BJ hBJ) (bdd_integrable _ hJsm B2 hB2)
  have hloss : loss M (πθ θ) - loss M πstar = (1 - M.γ) * ∫ s, (J s - costToGo M πstar s) ∂M.ρ := by
    unfold loss; rw [hsub]; ring
  have h1g : 0 < 1 - M.γ := by linarith
  rw [hBθ, hloss]
  set X := ∫ s, (J s - W s) ∂M.ρ
  set Y := ∫ s, (J s - W s) ∂η
  have hX : 0 ≤ X := integral_nonneg hDnn
  -- (1-γ) ∫|J-J*| ≤ κ X
  have step1 : (1 - M.γ) * ∫ s, (J s - costToGo M πstar s) ∂M.ρ ≤ κ * X := by
    have := mul_le_mul_of_nonneg_left (hle.trans hconc) h1g.le
    calc _ ≤ _ := this
      _ = κ * X := by field_simp
  have step2 : (1 - M.γ) * X ≤ Y := hf
  have step3 : Y ≤ ∫ s, J s ∂η - piObjective M πθ θ θp := by rw [hint1] at *; linarith
  calc _ ≤ κ * X := step1
    _ = κ / (1 - M.γ) * ((1 - M.γ) * X) := by field_simp
    _ ≤ κ / (1 - M.γ) * (∫ s, J s ∂η - piObjective M πθ θ θp) :=
        mul_le_mul_of_nonneg_left (step2.trans step3) (div_nonneg hκ.le h1g.le)

end p1
end PGLandscape.GradDom

theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (M : PGLandscape.Closure.MDP S A)
    (πstar : PGLandscape.Closure.MPolicy S A) (hopt : PGLandscape.Closure.IsOptimal M πstar) (hA1 : PGLandscape.Closure.Assumption1 M πstar)
    (hA2 : PGLandscape.Closure.Assumption2 M)
    {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (πθ : EuclideanSpace ℝ (Fin d) → PGLandscape.Closure.MPolicy S A)
    (hΘ : PGLandscape.Closure.IsPolicyClass M Θ πθ) (hC1 : PGLandscape.Closure.Condition1 M Θ πθ)
    (κ : ℝ) (hκ : 0 < κ) (hκb : PGLandscape.Closure.IsConcBound M Θ πθ πstar κ)
    (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ Θ) :
    ∃ θplus ∈ Θ, (∀ θ' ∈ Θ, PGLandscape.Closure.piObjective M πθ θ θplus ≤ PGLandscape.Closure.piObjective M πθ θ θ') ∧
      PGLandscape.Closure.loss M (πθ θ) - PGLandscape.Closure.loss M πstar ≤
        κ / (1 - M.γ) * (PGLandscape.Closure.piObjective M πθ θ θ - PGLandscape.Closure.piObjective M πθ θ θplus) :=
  PGLandscape.GradDom.main M πstar hopt hA1 hA2 Θ πθ hΘ hC1 κ hκ hκb θ hθ
