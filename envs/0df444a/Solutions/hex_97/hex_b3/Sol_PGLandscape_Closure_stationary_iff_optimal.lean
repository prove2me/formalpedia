-- Prove2me | solution 1 for PGLandscape.Closure.stationary_iff_optimal
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:16:21.48279+00:00
-- url     : https://prove2.me/submissions/77888681-43c2-41ef-a744-130091ae0f23

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP
import Definitions.hex_f8.hex_db.Def_PGLandscape_Closure_Conditions

open MeasureTheory ProbabilityTheory PGLandscape.Closure


namespace PGLandscape.Closure.Aux

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- bounded measurable -/
def BM (f : S → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ s, |f s| ≤ C

lemma BM.const (c : ℝ) : BM (fun _ : S => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma BM.add {f g : S → ℝ} (hf : BM f) (hg : BM g) : BM (fun s => f s + g s) := by
  obtain ⟨hf1, C, hC⟩ := hf; obtain ⟨hg1, D, hD⟩ := hg
  exact ⟨hf1.add hg1, C + D, fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩

lemma BM.sub {f g : S → ℝ} (hf : BM f) (hg : BM g) : BM (fun s => f s - g s) := by
  obtain ⟨hf1, C, hC⟩ := hf; obtain ⟨hg1, D, hD⟩ := hg
  exact ⟨hf1.sub hg1, C + D, fun s => (abs_sub _ _).trans (add_le_add (hC s) (hD s))⟩

lemma BM.mul_const {f : S → ℝ} (hf : BM f) (c : ℝ) : BM (fun s => c * f s) := by
  obtain ⟨hf1, C, hC⟩ := hf
  exact ⟨hf1.const_mul c, |c| * C, fun s => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg _)⟩

lemma BM.integrable {f : S → ℝ} (hf : BM f) (μ : Measure S) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf1, C, hC⟩ := hf
  exact Integrable.of_bound hf1.aestronglyMeasurable C (Filter.Eventually.of_forall fun s => by simpa using hC s)

lemma BM.abs_integral_le {f : S → ℝ} {C : ℝ} (hC : ∀ s, |f s| ≤ C) (μ : Measure S) [IsProbabilityMeasure μ] :
    |∫ s, f s ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C) (Filter.Eventually.of_forall fun s => by simpa using hC s)
  simpa using this

lemma BM.kernel {f : S → ℝ} (hf : BM f) (κ : Kernel S S) [IsMarkovKernel κ] :
    BM (fun s => ∫ x, f x ∂κ s) := by
  obtain ⟨hf1, C, hC⟩ := hf
  exact ⟨hf1.stronglyMeasurable.integral_kernel.measurable, C, fun s => BM.abs_integral_le hC _⟩

section

variable (M : MDP S A) (π : MPolicy S A)

lemma stepKernel_apply (s : S) : stepKernel M π s = M.P (s, π.1 s) := by
  simp [stepKernel, Kernel.comap_apply]

instance : IsMarkovKernel (stepKernel M π) := by unfold stepKernel; infer_instance

instance iter_markov : ∀ t, IsMarkovKernel (iterKernel M π t)
  | 0 => by unfold iterKernel; infer_instance
  | t + 1 => by
      unfold iterKernel
      haveI := iter_markov t
      infer_instance

lemma iter_succ_left : ∀ t, iterKernel M π (t + 1) = iterKernel M π t ∘ₖ stepKernel M π
  | 0 => by simp [iterKernel]
  | t + 1 => by
      have ih := iter_succ_left t
      calc iterKernel M π (t + 2) = stepKernel M π ∘ₖ iterKernel M π (t + 1) := rfl
        _ = stepKernel M π ∘ₖ (iterKernel M π t ∘ₖ stepKernel M π) := by rw [← ih]
        _ = (stepKernel M π ∘ₖ iterKernel M π t) ∘ₖ stepKernel M π := by rw [Kernel.comp_assoc]
        _ = iterKernel M π (t + 1) ∘ₖ stepKernel M π := rfl

lemma gpi_BM : BM (fun s => M.g (s, π.1 s)) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  exact ⟨M.g_measurable.comp (measurable_id.prodMk π.2), C, fun s => hC _⟩

lemma iter_int_succ_right {f : S → ℝ} (hf : BM f) (t : ℕ) (s : S) :
    ∫ x, f x ∂(iterKernel M π (t + 1) s) = ∫ y, (∫ x, f x ∂(stepKernel M π y)) ∂(iterKernel M π t s) := by
  show ∫ x, f x ∂((stepKernel M π ∘ₖ iterKernel M π t) s) = _
  exact Kernel.integral_comp (hf.integrable _)

lemma iter_int_succ_left {f : S → ℝ} (hf : BM f) (t : ℕ) (s : S) :
    ∫ x, f x ∂(iterKernel M π (t + 1) s) = ∫ y, (∫ x, f x ∂(iterKernel M π t y)) ∂(stepKernel M π s) := by
  rw [iter_succ_left]
  exact Kernel.integral_comp (hf.integrable _)

lemma iter_BM {f : S → ℝ} (hf : BM f) (t : ℕ) : BM (fun s => ∫ x, f x ∂(iterKernel M π t s)) :=
  hf.kernel _

lemma integral_bind_kernel {f : S → ℝ} (hf : BM f) (μ : Measure S) [IsProbabilityMeasure μ]
    (κ : Kernel S S) [IsMarkovKernel κ] :
    ∫ x, f x ∂(μ.bind κ) = ∫ y, (∫ x, f x ∂(κ y)) ∂μ := by
  have h : μ.bind κ = (κ ∘ₖ Kernel.const Unit μ) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  have hp : IsProbabilityMeasure ((κ ∘ₖ Kernel.const Unit μ) ()) := inferInstance
  rw [h]
  exact Kernel.integral_comp (η := κ) (κ := Kernel.const Unit μ) (a := ()) (f := f) (hf.integrable _) |>.trans (by simp)

end

lemma tsum_measurable {F : ℕ → S → ℝ} (hF : ∀ n, Measurable (F n)) {c : ℕ → ℝ}
    (hc : Summable c) (hb : ∀ n x, |F n x| ≤ c n) : Measurable (fun x => ∑' n, F n x) := by
  have hs : ∀ x, Summable (fun n => F n x) := fun x =>
    Summable.of_norm_bounded hc (fun n => by simpa using hb n x)
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ Finset.range N, F n x)
    (fun N => Finset.measurable_sum _ (fun n _ => hF n)) ?_
  exact tendsto_pi_nhds.2 fun x => (hs x).hasSum.tendsto_sum_nat

lemma tsum_BM {F : ℕ → S → ℝ} (hF : ∀ n, Measurable (F n)) {c : ℕ → ℝ}
    (hc : Summable c) (hb : ∀ n x, |F n x| ≤ c n) : BM (fun x => ∑' n, F n x) := by
  refine ⟨tsum_measurable hF hc hb, ∑' n, c n, fun x => ?_⟩
  have := tsum_of_norm_bounded hc.hasSum (f := fun n => F n x) (fun n => by simpa using hb n x)
  simpa using this

lemma integral_tsum_BM {F : ℕ → S → ℝ} (hF : ∀ n, Measurable (F n)) {c : ℕ → ℝ}
    (hc : Summable c) (hb : ∀ n x, |F n x| ≤ c n) (μ : Measure S) [IsProbabilityMeasure μ] :
    ∫ x, ∑' n, F n x ∂μ = ∑' n, ∫ x, F n x ∂μ := by
  have hint : ∀ n, Integrable (F n) μ := fun n =>
    BM.integrable ⟨hF n, c n, fun x => hb n x⟩ μ
  have hsum : Summable fun n => ∫ x, ‖F n x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) hc
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => ‖F n x‖) (C := c n)
      (Filter.Eventually.of_forall fun x => by simpa using hb n x)
    simpa using (le_abs_self _).trans this
  exact (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq.symm

section
variable (M : MDP S A) (π : MPolicy S A)

lemma gbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |M.g (s, π.1 s)| ≤ C := by
  obtain ⟨C, hC⟩ := M.g_bounded
  exact ⟨|C|, abs_nonneg _, fun s => (hC _).trans (le_abs_self _)⟩

end
section
variable (M : MDP S A) (π : MPolicy S A)

noncomputable def Vt (t : ℕ) (s : S) : ℝ := ∫ x, M.g (x, π.1 x) ∂(iterKernel M π t s)

lemma Vt_bound (t : ℕ) (s : S) : |Vt M π t s| ≤ Classical.choose (gbound M π) :=
  BM.abs_integral_le (Classical.choose_spec (gbound M π)).2 _

lemma Vt_meas (t : ℕ) : Measurable (Vt M π t) := (iter_BM M π (gpi_BM M π) t).1

lemma gam_summable : Summable (fun t : ℕ => M.γ ^ t * Classical.choose (gbound M π)) :=
  (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_right _

lemma term_bound (t : ℕ) (s : S) : |M.γ ^ t * Vt M π t s| ≤ M.γ ^ t * Classical.choose (gbound M π) := by
  rw [abs_mul, abs_of_pos (pow_pos M.γ_pos t)]
  exact mul_le_mul_of_nonneg_left (Vt_bound M π t s) (pow_pos M.γ_pos t).le

lemma costToGo_eq (s : S) : costToGo M π s = ∑' t : ℕ, M.γ ^ t * Vt M π t s := rfl

lemma costToGo_BM : BM (costToGo M π) := by
  have := tsum_BM (F := fun t s => M.γ ^ t * Vt M π t s) (fun t => (Vt_meas M π t).const_mul _)
    (gam_summable M π) (term_bound M π)
  exact this

lemma costToGo_bellman (s : S) : costToGo M π s = bellmanPi M π.1 (costToGo M π) s := by
  have hsum : Summable (fun t : ℕ => M.γ ^ t * Vt M π t s) :=
    Summable.of_norm_bounded (gam_summable M π) (fun t => by simpa using term_bound M π t s)
  rw [costToGo_eq, hsum.tsum_eq_zero_add]
  have h0 : M.γ ^ 0 * Vt M π 0 s = M.g (s, π.1 s) := by
    simp only [pow_zero, one_mul, Vt, iterKernel, Kernel.id_apply]
    rw [integral_dirac' _ _ (gpi_BM M π).1.stronglyMeasurable]
  have h1 : ∀ t : ℕ, M.γ ^ (t + 1) * Vt M π (t + 1) s =
      M.γ * ∫ y, M.γ ^ t * Vt M π t y ∂(stepKernel M π s) := by
    intro t
    rw [integral_const_mul, Vt, iter_int_succ_left M π (gpi_BM M π) t s]
    simp only [Vt]; ring
  simp_rw [h1]
  rw [h0, tsum_mul_left, ← integral_tsum_BM (F := fun t y => M.γ ^ t * Vt M π t y)
    (fun t => (Vt_meas M π t).const_mul _) (gam_summable M π) (term_bound M π)]
  simp only [bellmanPi, stepKernel_apply]
  rfl

end
section
variable (M : MDP S A) (π : MPolicy S A)

noncomputable def mu (ν : Measure S) (t : ℕ) : Measure S := ν.bind (iterKernel M π t)

instance mu_prob (ν : Measure S) [IsProbabilityMeasure ν] (t : ℕ) : IsProbabilityMeasure (mu M π ν t) :=
  ⟨by simp [mu]⟩

lemma mu_zero (ν : Measure S) : mu M π ν 0 = ν := by
  simp [mu, iterKernel]

lemma mu_integral (ν : Measure S) [IsProbabilityMeasure ν] {f : S → ℝ} (hf : BM f) (t : ℕ) :
    ∫ x, f x ∂(mu M π ν t) = ∫ y, (∫ x, f x ∂(iterKernel M π t y)) ∂ν :=
  integral_bind_kernel hf ν _

lemma mu_succ (ν : Measure S) [IsProbabilityMeasure ν] {f : S → ℝ} (hf : BM f) (t : ℕ) :
    ∫ x, f x ∂(mu M π ν (t + 1)) = ∫ y, (∫ x, f x ∂(stepKernel M π y)) ∂(mu M π ν t) := by
  rw [mu_integral M π ν hf, mu_integral M π ν (hf.kernel _)]
  simp_rw [iter_int_succ_right M π hf]

lemma pdl_core (ν : Measure S) [IsProbabilityMeasure ν] {D h : S → ℝ} (hD : BM D) (hh : BM h)
    (hrel : ∀ s, D s = h s + M.γ * ∫ y, D y ∂(stepKernel M π s)) :
    ∫ s, D s ∂ν = ∑' t : ℕ, M.γ ^ t * ∫ s, h s ∂(mu M π ν t) := by
  have hPD : BM (fun s => ∫ y, D y ∂(stepKernel M π s)) := hD.kernel _
  have key : ∀ N : ℕ, ∫ s, D s ∂ν = ∑ t ∈ Finset.range N, M.γ ^ t * ∫ s, h s ∂(mu M π ν t)
      + M.γ ^ N * ∫ s, D s ∂(mu M π ν N) := by
    intro N
    induction N with
    | zero => simp [mu_zero]
    | succ N ih =>
      have e : ∫ s, D s ∂(mu M π ν N) = ∫ s, h s ∂(mu M π ν N) + M.γ * ∫ s, D s ∂(mu M π ν (N+1)) := by
        rw [mu_succ M π ν hD, ← integral_const_mul, ← integral_add (hh.integrable _) ((hPD.mul_const _).integrable _)]
        exact integral_congr_ae (Filter.Eventually.of_forall hrel)
      rw [ih, e, Finset.sum_range_succ]; ring
  obtain ⟨Ch, hCh⟩ := hh.2
  obtain ⟨Cd, hCd⟩ := hD.2
  have hsm : Summable (fun t : ℕ => M.γ ^ t * ∫ s, h s ∂(mu M π ν t)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_right Ch) (fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (pow_pos M.γ_pos t).le]
    exact mul_le_mul_of_nonneg_left (by simpa using BM.abs_integral_le hCh (mu M π ν t)) (pow_pos M.γ_pos t).le
  symm
  have ht : Filter.Tendsto (fun N : ℕ => M.γ ^ N * ∫ s, D s ∂(mu M π ν N)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => M.γ ^ N * Cd) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_pos.le M.γ_lt_one).mul_const Cd
    refine squeeze_zero_norm (fun N => ?_) h1
    rw [norm_mul, Real.norm_of_nonneg (pow_pos M.γ_pos N).le]
    exact mul_le_mul_of_nonneg_left (by simpa using BM.abs_integral_le hCd (mu M π ν N)) (pow_pos M.γ_pos N).le
  have hlim : Filter.Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N, M.γ ^ t * ∫ s, h s ∂(mu M π ν t))
      Filter.atTop (nhds (∫ s, D s ∂ν)) := by
    have : (fun N : ℕ => ∑ t ∈ Finset.range N, M.γ ^ t * ∫ s, h s ∂(mu M π ν t)) =
        fun N => ∫ s, D s ∂ν - M.γ ^ N * ∫ s, D s ∂(mu M π ν N) := by
      funext N; rw [key N]; ring
    rw [this]
    simpa using (tendsto_const_nhds (x := ∫ s, D s ∂ν)).sub ht
  exact (hsm.hasSum_iff_tendsto_nat.2 hlim).tsum_eq

end
section
variable (M : MDP S A)

lemma bellmanPi_BM (π : MPolicy S A) {J : S → ℝ} (hJ : BM J) : BM (bellmanPi M π.1 J) := by
  have h1 := (gpi_BM M π)
  have h2 : BM (fun s => ∫ s', J s' ∂(stepKernel M π s)) := hJ.kernel _
  have := h1.add (h2.mul_const M.γ)
  have e : bellmanPi M π.1 J = fun s => M.g (s, π.1 s) + M.γ * ∫ s', J s' ∂(stepKernel M π s) := by
    funext s; simp [bellmanPi, stepKernel_apply]
  rw [e]; exact this

lemma occ_univ (π : MPolicy S A) : occupancy M π Set.univ = 1 := by
  unfold occupancy
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul]
  have : ∀ t : ℕ, (M.ρ.bind (iterKernel M π t)) Set.univ = 1 := fun t => by
    have := (mu_prob M π M.ρ t).measure_univ; simpa [mu] using this
  simp_rw [this, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by have := M.γ_pos; have := M.γ_lt_one; positivity)]
  · have : ∑' t : ℕ, (1 - M.γ) * M.γ ^ t = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one M.γ_pos.le M.γ_lt_one]
      have := M.γ_lt_one
      exact mul_inv_cancel₀ (by linarith)
    rw [this]; simp
  · exact (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left _

instance occ_prob (π : MPolicy S A) : IsProbabilityMeasure (occupancy M π) := ⟨occ_univ M π⟩

lemma occ_integral (π : MPolicy S A) {f : S → ℝ} (hf : BM f) :
    ∫ s, f s ∂(occupancy M π) = ∑' t : ℕ, (1 - M.γ) * M.γ ^ t * ∫ s, f s ∂(mu M π M.ρ t) := by
  unfold occupancy
  have hint : Integrable f (Measure.sum (fun t : ℕ => ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) • M.ρ.bind (iterKernel M π t))) :=
    hf.integrable (occupancy M π)
  have := (hasSum_integral_measure hint).tsum_eq
  rw [← this]
  congr 1; funext t
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by have := M.γ_pos; have := M.γ_lt_one; positivity)]
  rfl

end
section
variable (M : MDP S A)

lemma pdl_gen (ν : Measure S) [IsProbabilityMeasure ν] (p q : MPolicy S A) :
    ∫ s, (costToGo M q s - costToGo M p s) ∂ν =
      ∑' t : ℕ, M.γ ^ t * ∫ s, (bellmanPi M q.1 (costToGo M p) s - costToGo M p s) ∂(mu M q ν t) := by
  have hJp := costToGo_BM M p
  have hJq := costToGo_BM M q
  have hT := bellmanPi_BM M q hJp
  apply pdl_core M q ν (hJq.sub hJp) (hT.sub hJp)
  intro s
  have h1 := costToGo_bellman M q s
  have hI1 : Integrable (costToGo M q) (stepKernel M q s) := hJq.integrable _
  have hI2 : Integrable (costToGo M p) (stepKernel M q s) := hJp.integrable _
  rw [integral_sub hI1 hI2]
  simp only [bellmanPi, stepKernel_apply] at h1 ⊢
  linarith

lemma loss_diff (p q : MPolicy S A) :
    loss M q - loss M p = ∫ s, (bellmanPi M q.1 (costToGo M p) s - costToGo M p s) ∂(occupancy M q) := by
  have hJp := costToGo_BM M p
  have hJq := costToGo_BM M q
  have hT := bellmanPi_BM M q hJp
  have hh := hT.sub hJp
  rw [occ_integral M q hh]
  simp_rw [mul_assoc]
  rw [tsum_mul_left, ← pdl_gen M M.ρ p q, loss, loss, ← mul_sub, integral_sub (hJq.integrable _) (hJp.integrable _)]

lemma loss_diff' (p q : MPolicy S A) :
    loss M q - loss M p = bellmanObj M q.1 (occupancy M q) (costToGo M p)
      - bellmanObj M p.1 (occupancy M q) (costToGo M p) := by
  have hJp := costToGo_BM M p
  rw [loss_diff]
  unfold bellmanObj
  rw [← integral_sub ((bellmanPi_BM M q hJp).integrable _) ((bellmanPi_BM M p hJp).integrable _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  have := costToGo_bellman M p s
  simp only at this ⊢
  linarith

end
section
variable (M : MDP S A) {d : ℕ}

lemma pg_main (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A)
    (hC0 : Condition0 M Θ πθ) (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ Θ) :
    (∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ θ ∈ U ∧ ContDiffOn ℝ 1 (lossParam M πθ) U) ∧
    ∃ F : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt (lossParam M πθ) F θ ∧
      HasFDerivAt (piObjective M πθ θ) F θ := by
  obtain ⟨U, hUo, hθU, hU⟩ := hC0 θ hθ
  set f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => bellmanObj M (πθ p.1).1 (occupancy M (πθ p.2)) (costToGo M (πθ θ)) with hf
  have hrel : ∀ x, lossParam M πθ x = lossParam M πθ θ + (f (x, x) - f (θ, x)) := by
    intro x
    have := loss_diff' M (πθ θ) (πθ x)
    simp only [lossParam, hf]
    linarith
  have hfd : HasFDerivAt f (fderiv ℝ f (θ, θ)) (θ, θ) :=
    ((hU.contDiffAt (hUo.mem_nhds hθU)).differentiableAt (by norm_num)).hasFDerivAt
  set F := fderiv ℝ f (θ, θ)
  have h1 : HasFDerivAt (fun x => f (x, x)) (F.comp ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) θ :=
    HasFDerivAt.comp (g := f) (f := fun x => (x, x)) θ (show HasFDerivAt f F ((θ, θ)) from hfd) ((hasFDerivAt_id θ).prodMk (hasFDerivAt_id θ))
  have h2 : HasFDerivAt (fun x => f (θ, x)) (F.comp ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prod (ContinuousLinearMap.id ℝ _))) θ :=
    HasFDerivAt.comp (g := f) (f := fun x => (θ, x)) θ (show HasFDerivAt f F ((θ, θ)) from hfd) ((hasFDerivAt_const θ θ).prodMk (hasFDerivAt_id θ))
  have h3 : HasFDerivAt (fun x => f (x, θ)) (F.comp ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))) θ :=
    HasFDerivAt.comp (g := f) (f := fun x => (x, θ)) θ (show HasFDerivAt f F ((θ, θ)) from hfd) ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const θ θ))
  have heq : (F.comp ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) -
      (F.comp ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prod (ContinuousLinearMap.id ℝ _)))
      = F.comp ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
    ext h
    have : ((h, h) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = (h, 0) + (0, h) := by simp
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply]
    rw [this, map_add]; ring
  refine ⟨⟨{x | (x, x) ∈ U} ∩ {x | (θ, x) ∈ U}, ?_, ⟨hθU, hθU⟩, ?_⟩, ?_⟩
  · exact (hUo.preimage (continuous_id.prodMk continuous_id)).inter (hUo.preimage (continuous_const.prodMk continuous_id))
  · have c1 : ContDiffOn ℝ 1 (fun x => f (x, x)) ({x | (x, x) ∈ U} ∩ {x | (θ, x) ∈ U}) :=
      hU.comp (contDiff_id.prodMk contDiff_id).contDiffOn (fun x hx => hx.1)
    have c2 : ContDiffOn ℝ 1 (fun x => f (θ, x)) ({x | (x, x) ∈ U} ∩ {x | (θ, x) ∈ U}) :=
      hU.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => hx.2)
    have := (contDiffOn_const (c := lossParam M πθ θ)).add (c1.sub c2)
    exact this.congr (fun x _ => hrel x)
  · have hl : HasFDerivAt (lossParam M πθ) (F.comp ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))) θ := by
      have := (hasFDerivAt_const (lossParam M πθ θ) θ).add (h1.sub h2)
      rw [zero_add, heq] at this
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hrel)
    exact ⟨_, hl, h3⟩

end
section
variable (M : MDP S A)

lemma val_bdd {J : S → ℝ} (hJ : BM J) (s : S) :
    BddBelow (Set.range fun a : M.As s => M.g (s, a.1) + M.γ * ∫ s', J s' ∂(M.P (s, a.1))) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  obtain ⟨CJ, hCJ⟩ := hJ.2
  refine ⟨-(|C|) - M.γ * |CJ|, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h1 := (abs_le.1 ((hC (s, a.1)).trans (le_abs_self C)))
  have h2 : |∫ s', J s' ∂(M.P (s, a.1))| ≤ |CJ| := by
    have := BM.abs_integral_le (f := J) (C := CJ) hCJ (M.P (s, a.1))
    exact this.trans (le_abs_self _)
  have h3 := (abs_le.1 h2)
  have := M.γ_pos
  nlinarith [h1.1, h3.1]

lemma bellmanOpt_le {J : S → ℝ} (hJ : BM J) (s : S) (a : A) (ha : a ∈ M.As s) :
    bellmanOpt M J s ≤ M.g (s, a) + M.γ * ∫ s', J s' ∂(M.P (s, a)) :=
  ciInf_le (f := fun a : M.As s => M.g (s, a.1) + M.γ * ∫ s', J s' ∂(M.P (s, a.1))) (val_bdd M hJ s) ⟨a, ha⟩

lemma le_bellmanOpt (J : S → ℝ) (s : S) (c : ℝ)
    (h : ∀ a ∈ M.As s, c ≤ M.g (s, a) + M.γ * ∫ s', J s' ∂(M.P (s, a))) :
    c ≤ bellmanOpt M J s := by
  haveI : Nonempty (M.As s) := (M.As_nonempty s).to_subtype
  exact le_ciInf fun a => h a.1 a.2

lemma bellmanOpt_mono {J J' : S → ℝ} (hJ : BM J) (hJ' : BM J') (hle : ∀ s, J s ≤ J' s) (s : S) :
    bellmanOpt M J s ≤ bellmanOpt M J' s := by
  apply le_bellmanOpt
  intro a ha
  refine (bellmanOpt_le M hJ s a ha).trans ?_
  have : ∫ s', J s' ∂(M.P (s, a)) ≤ ∫ s', J' s' ∂(M.P (s, a)) :=
    integral_mono (hJ.integrable _) (hJ'.integrable _) hle
  have := M.γ_pos
  nlinarith

lemma opt_attain {J : S → ℝ} (hJ : BM J) (hA2 : Assumption2 M) :
    ∃ π : MPolicy S A, IsFeasible M π ∧ ∀ s, bellmanPi M π.1 J s = bellmanOpt M J s := by
  obtain ⟨π, hπ, hmin⟩ := hA2 J hJ.1 hJ.2
  refine ⟨π, hπ, fun s => le_antisymm ?_ ?_⟩
  · exact le_bellmanOpt M J s _ (fun a ha => hmin s a ha)
  · exact bellmanOpt_le M hJ s (π.1 s) (hπ s)

lemma bellmanOpt_BM {J : S → ℝ} (hJ : BM J) (hA2 : Assumption2 M) : BM (bellmanOpt M J) := by
  obtain ⟨π, _, h⟩ := opt_attain M hJ hA2
  have := bellmanPi_BM M π hJ
  have e : bellmanOpt M J = bellmanPi M π.1 J := funext fun s => (h s).symm
  rw [e]; exact this

lemma bellmanOpt_le_J (π : MPolicy S A) (hπ : IsFeasible M π) (s : S) :
    bellmanOpt M (costToGo M π) s ≤ costToGo M π s := by
  have := bellmanOpt_le M (costToGo_BM M π) s (π.1 s) (hπ s)
  rw [costToGo_bellman M π s]
  exact this

lemma opt_bellman (πstar : MPolicy S A) (hopt : IsOptimal M πstar) (hA2 : Assumption2 M) (s : S) :
    bellmanOpt M (costToGo M πstar) s = costToGo M πstar s := by
  have hJs := costToGo_BM M πstar
  apply le_antisymm (bellmanOpt_le_J M πstar hopt.1 s)
  obtain ⟨π', hπ'f, hπ'⟩ := opt_attain M hJs hA2
  -- T_π' J* ≤ J*
  have hle : ∀ x, bellmanPi M π'.1 (costToGo M πstar) x ≤ costToGo M πstar x := fun x => by
    rw [hπ' x]; exact bellmanOpt_le_J M πstar hopt.1 x
  have hJ' := costToGo_BM M π'
  have hdiff : ∀ x, costToGo M π' x ≤ costToGo M πstar x := by
    intro x
    haveI : IsProbabilityMeasure (Measure.dirac x) := inferInstance
    have h := pdl_gen M (Measure.dirac x) πstar π'
    have hd : ∫ s, (costToGo M π' s - costToGo M πstar s) ∂(Measure.dirac x) = costToGo M π' x - costToGo M πstar x :=
      integral_dirac' (fun s => costToGo M π' s - costToGo M πstar s) x (hJ'.1.sub hJs.1).stronglyMeasurable
    rw [hd] at h
    have : ∑' t : ℕ, M.γ ^ t * ∫ s, (bellmanPi M π'.1 (costToGo M πstar) s - costToGo M πstar s) ∂(mu M π' (Measure.dirac x) t) ≤ 0 := by
      refine tsum_nonpos fun t => ?_
      refine mul_nonpos_of_nonneg_of_nonpos (pow_pos M.γ_pos t).le (integral_nonpos fun y => ?_)
      simpa using hle y
    linarith
  have heq : ∀ x, costToGo M π' x = costToGo M πstar x := fun x =>
    le_antisymm (hdiff x) (hopt.2 π' hπ'f x)
  have e : bellmanPi M π'.1 (costToGo M πstar) s = costToGo M πstar s := by
    have := costToGo_bellman M π' s
    have e2 : costToGo M π' = costToGo M πstar := funext heq
    rw [e2] at this
    exact this.symm
  rw [← e, hπ' s]

end
section
variable (M : MDP S A)

lemma avg_bellman (πstar : MPolicy S A) (hopt : IsOptimal M πstar)
    (hA1 : Assumption1 M πstar) (hA2 : Assumption2 M) (π : MPolicy S A) (hπ : IsFeasible M π) :
    loss M π = loss M πstar ↔
      ∫ s, (costToGo M π s - bellmanOpt M (costToGo M π) s) ∂M.ρ = 0 := by
  have hJ := costToGo_BM M π
  have hJs := costToGo_BM M πstar
  have hTJ := bellmanOpt_BM M hJ hA2
  have hd : BM (fun s => costToGo M π s - bellmanOpt M (costToGo M π) s) := hJ.sub hTJ
  have hd0 : ∀ s, 0 ≤ costToGo M π s - bellmanOpt M (costToGo M π) s := fun s => by
    have := bellmanOpt_le_J M π hπ s; linarith
  have hJle : ∀ s, costToGo M πstar s ≤ costToGo M π s := hopt.2 π hπ
  have hd1 : ∀ s, costToGo M π s - bellmanOpt M (costToGo M π) s ≤ costToGo M π s - costToGo M πstar s := fun s => by
    have := bellmanOpt_mono M hJs hJ hJle s
    have := opt_bellman M πstar hopt hA2 s
    linarith
  have hloss : loss M π - loss M πstar = (1 - M.γ) * ∫ s, (costToGo M π s - costToGo M πstar s) ∂M.ρ := by
    rw [loss, loss, ← mul_sub, integral_sub (hJ.integrable _) (hJs.integrable _)]
  have h1g : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  have hnonneg : 0 ≤ ∫ s, (costToGo M π s - bellmanOpt M (costToGo M π) s) ∂M.ρ :=
    integral_nonneg hd0
  constructor
  · intro h
    have hz : ∫ s, (costToGo M π s - costToGo M πstar s) ∂M.ρ = 0 := by
      have : (1 - M.γ) * ∫ s, (costToGo M π s - costToGo M πstar s) ∂M.ρ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    refine le_antisymm ?_ hnonneg
    rw [← hz]
    exact integral_mono (hd.integrable _) ((hJ.sub hJs).integrable _) hd1
  · intro h
    have hae : ∀ᵐ s ∂M.ρ, costToGo M π s - bellmanOpt M (costToGo M π) s = 0 := by
      have := (integral_eq_zero_iff_of_nonneg hd0 (hd.integrable _)).1 h
      exact this
    have hae' : ∀ᵐ s ∂(occupancy M πstar), costToGo M π s - bellmanOpt M (costToGo M π) s = 0 :=
      hA1.ae_le hae
    have hdiff := loss_diff M π πstar
    have hpos : 0 ≤ ∫ s, (bellmanPi M πstar.1 (costToGo M π) s - costToGo M π s) ∂(occupancy M πstar) := by
      apply integral_nonneg_of_ae
      filter_upwards [hae'] with s hs
      have := bellmanOpt_le M hJ s (πstar.1 s) (hopt.1 s)
      have e : bellmanPi M πstar.1 (costToGo M π) s = M.g (s, πstar.1 s) + M.γ * ∫ s', costToGo M π s' ∂(M.P (s, πstar.1 s)) := rfl
      simp only [Pi.zero_apply]
      linarith
    have hle : loss M πstar ≤ loss M π := by
      rw [loss, loss]
      apply mul_le_mul_of_nonneg_left _ h1g.le
      exact integral_mono (hJs.integrable _) (hJ.integrable _) hJle
    linarith

end
section
variable (M : MDP S A) {d : ℕ}

lemma stat_bellman (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A)
    (hC0 : Condition0 M Θ πθ) (hC2 : Condition2A M Θ πθ) (θ : EuclideanSpace ℝ (Fin d))
    (hstat : IsStationary (lossParam M πθ) Θ θ) :
    ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ θ)) = piObjective M πθ θ θ ∧
      ∀ θ' ∈ Θ, ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ θ)) ≤ piObjective M πθ θ θ' := by
  obtain ⟨hθ, hdiff, hineq⟩ := hstat
  have h1 : ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ θ)) = piObjective M πθ θ θ := by
    unfold piObjective bellmanObj
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => costToGo_bellman M (πθ θ) s)
  refine ⟨h1, fun θ' hθ' => ?_⟩
  obtain ⟨_, F, hl, hp⟩ := pg_main M Θ πθ hC0 θ hθ
  have hst : IsStationary (piObjective M πθ θ) Θ θ := by
    refine ⟨hθ, hp.differentiableAt, fun x' hx' => ?_⟩
    have := hineq x' hx'
    simpa only [gradient, hl.fderiv, hp.fderiv] using this
  rw [h1]
  exact hC2 θ hθ θ hst θ' hθ'

lemma occ_ge (π : MPolicy S A) {f : S → ℝ} (hf : BM f) (hnn : ∀ s, 0 ≤ f s) :
    (1 - M.γ) * ∫ s, f s ∂M.ρ ≤ ∫ s, f s ∂(occupancy M π) := by
  rw [occ_integral M π hf]
  obtain ⟨C, hC⟩ := hf.2
  have h1g : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  have hpos : ∀ t : ℕ, 0 ≤ (1 - M.γ) * M.γ ^ t := fun t => mul_nonneg h1g.le (pow_pos M.γ_pos t).le
  have hsm : Summable (fun t : ℕ => (1 - M.γ) * M.γ ^ t * ∫ s, f s ∂(mu M π M.ρ t)) := by
    refine Summable.of_norm_bounded (((summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left (1 - M.γ)).mul_right C) (fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hpos t)]
    exact mul_le_mul_of_nonneg_left (by simpa using BM.abs_integral_le hC (mu M π M.ρ t)) (hpos t)
  have h0 := hsm.le_tsum 0 (fun j _ => mul_nonneg (hpos j) (integral_nonneg hnn))
  simpa [mu_zero] using h0

end
end PGLandscape.Closure.Aux

theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (πstar : MPolicy S A) (hopt : IsOptimal M πstar)
    (hA1 : Assumption1 M πstar) (hA2 : Assumption2 M) {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A)
    (hΘ : IsPolicyClass M Θ πθ) (hC0 : Condition0 M Θ πθ) (hC1 : Condition1 M Θ πθ)
    (hC2 : Condition2A M Θ πθ) :
    (∀ θ ∈ Θ, ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ θ ∈ U ∧
        ContDiffOn ℝ 1 (lossParam M πθ) U) ∧
      ∀ θ ∈ Θ, (IsStationary (lossParam M πθ) Θ θ ↔ loss M (πθ θ) = loss M πstar) := by
  open PGLandscape.Closure.Aux in
  refine ⟨fun θ hθ => (pg_main M Θ πθ hC0 θ hθ).1, fun θ hθ => ⟨fun hstat => ?_, fun heq => ?_⟩⟩
  · open PGLandscape.Closure.Aux in
    have hfeas : IsFeasible M (πθ θ) := hΘ.2 θ hθ
    rw [avg_bellman M πstar hopt hA1 hA2 (πθ θ) hfeas]
    obtain ⟨h1, _⟩ := stat_bellman M Θ πθ hC0 hC2 θ hstat
    obtain ⟨θp, hθp, hθp2⟩ := hC1 θ hθ
    have hJ := costToGo_BM M (πθ θ)
    have hTJ := bellmanOpt_BM M hJ hA2
    obtain ⟨π', _, hπ'⟩ := opt_attain M hJ hA2
    have hsta := hstat
    have hineq := (stat_bellman M Θ πθ hC0 hC2 θ hsta).2 θp hθp
    have hb := hθp2 π' ‹_›
    have hB : bellmanObj M π'.1 (occupancy M (πθ θ)) (costToGo M (πθ θ)) =
        ∫ s, bellmanOpt M (costToGo M (πθ θ)) s ∂(occupancy M (πθ θ)) := by
      unfold bellmanObj
      exact integral_congr_ae (Filter.Eventually.of_forall hπ')
    have hd : BM (fun s => costToGo M (πθ θ) s - bellmanOpt M (costToGo M (πθ θ)) s) := hJ.sub hTJ
    have hd0 : ∀ s, 0 ≤ costToGo M (πθ θ) s - bellmanOpt M (costToGo M (πθ θ)) s := fun s => by
      have := bellmanOpt_le_J M (πθ θ) hfeas s; linarith
    have hint : ∫ s, (costToGo M (πθ θ) s - bellmanOpt M (costToGo M (πθ θ)) s) ∂(occupancy M (πθ θ)) ≤ 0 := by
      rw [integral_sub (hJ.integrable _) (hTJ.integrable _), ← hB]
      linarith
    have hge := occ_ge M (πθ θ) hd hd0
    have h1g : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
    have hnn : 0 ≤ ∫ s, (costToGo M (πθ θ) s - bellmanOpt M (costToGo M (πθ θ)) s) ∂M.ρ := integral_nonneg hd0
    refine le_antisymm ?_ hnn
    by_contra hcon
    push_neg at hcon
    have := mul_pos h1g hcon
    linarith
  · open PGLandscape.Closure.Aux in
    obtain ⟨_, F, hl, _⟩ := pg_main M Θ πθ hC0 θ hθ
    have hmin : IsMinOn (lossParam M πθ) Θ θ := by
      intro θ' hθ'
      show lossParam M πθ θ ≤ lossParam M πθ θ'
      have h1g : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
      unfold lossParam
      rw [heq, loss, loss]
      apply mul_le_mul_of_nonneg_left _ h1g.le
      exact integral_mono ((costToGo_BM M πstar).integrable _) ((costToGo_BM M (πθ θ')).integrable _)
        (hopt.2 (πθ θ') (hΘ.2 θ' hθ'))
    refine ⟨hθ, hl.differentiableAt, fun x' hx' => ?_⟩
    have hpos := (hmin.localize).hasFDerivWithinAt_nonneg hl.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hΘ.1.segment_subset hθ hx'))
    rw [real_inner_comm]
    simpa [gradient, InnerProductSpace.toDual_symm_apply, hl.fderiv] using hpos
