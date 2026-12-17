-- Prove2me | solution 1 for PGLandscape.FiniteHorizon.lemma1_minimizer_iff_ae
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:21:13.465802+00:00
-- url     : https://prove2.me/submissions/2fe3548f-375b-4a9f-909c-612c2b4b102c

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP
set_option autoImplicit false
namespace PGLandscape.FiniteHorizon

open MeasureTheory ProbabilityTheory PGLandscape.Closure

theorem iter_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : MPolicy S A) (t : ℕ) : IsMarkovKernel (iterKernel M π t) := by
  induction t with
  | zero => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel S S))
  | succ t ih =>
    haveI := ih
    haveI : IsMarkovKernel (stepKernel M π) := by
      unfold stepKernel; infer_instance
    exact (inferInstance : IsMarkovKernel (stepKernel M π ∘ₖ iterKernel M π t))

theorem term_meas {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    Measurable (fun s => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) := by
  have hg : Measurable (fun s' => M.g (s', π.1 s')) :=
    M.g_measurable.comp (measurable_id.prodMk π.2)
  have := (hg.stronglyMeasurable.integral_kernel (κ := iterKernel M π t)).measurable
  exact this.const_mul _

theorem term_bound {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : MPolicy S A) (C : ℝ) (hC : ∀ p, |M.g p| ≤ C) (t : ℕ) (s : S) :
    ‖M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)‖ ≤ C * M.γ ^ t := by
  haveI := iter_markov M π t
  rw [norm_mul, norm_pow, Real.norm_of_nonneg M.γ_pos.le]
  have : ‖∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)‖ ≤ C := by
    refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp)
    exact Filter.Eventually.of_forall (fun x => by simpa using hC _)
  calc M.γ ^ t * _ ≤ M.γ ^ t * C := by gcongr; exact pow_nonneg M.γ_pos.le t
    _ = _ := mul_comm _ _

theorem ctg_meas {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : MPolicy S A) : Measurable (costToGo M π) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hsum : ∀ s, Summable (fun t : ℕ => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) := by
    intro s
    refine Summable.of_norm_bounded (g := fun t : ℕ => C * M.γ ^ t) ?_ (fun t => term_bound M π C hC t s)
    exact (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left _
  have : Measurable (fun s => ∑' t : ℕ, M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) := by
    refine measurable_of_tendsto_metrizable (f := fun n s => ∑ t ∈ Finset.range n,
      M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) (fun n => ?_) ?_
    · exact Finset.measurable_sum _ (fun t _ => term_meas M π t)
    · rw [tendsto_pi_nhds]; intro s; exact (hsum s).hasSum.tendsto_sum_nat
  exact this

theorem ctg_bdd {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : MPolicy S A) : ∃ B : ℝ, ∀ s, ‖costToGo M π s‖ ≤ B := by
  obtain ⟨C, hC⟩ := M.g_bounded
  refine ⟨∑' t : ℕ, C * M.γ ^ t, fun s => ?_⟩
  have hs : Summable (fun t : ℕ => C * M.γ ^ t) :=
    (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left _
  exact tsum_of_norm_bounded hs.hasSum (fun t => term_bound M π C hC t s)

theorem ctg_int {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (π : MPolicy S A) : Integrable (costToGo M π) M.ρ := by
  obtain ⟨B, hB⟩ := ctg_bdd M π
  exact Integrable.of_bound (ctg_meas M π).aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem main {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (πstar : PGLandscape.Closure.MPolicy S A) (hopt : PGLandscape.Closure.IsOptimal M πstar)
    (π : PGLandscape.Closure.MPolicy S A) (hπ : PGLandscape.Closure.IsFeasible M π) :
    (∀ π' : PGLandscape.Closure.MPolicy S A, PGLandscape.Closure.IsFeasible M π' → PGLandscape.Closure.loss M π ≤ PGLandscape.Closure.loss M π') ↔
      ∀ᵐ s ∂M.ρ, PGLandscape.Closure.costToGo M π s = PGLandscape.Closure.costToGo M πstar s := by
  have h1 := M.γ_lt_one
  have hpos : 0 < 1 - M.γ := by linarith
  constructor
  · intro h
    have hle := h πstar hopt.1
    unfold loss at hle
    have hle' : ∫ s, costToGo M π s ∂M.ρ ≤ ∫ s, costToGo M πstar s ∂M.ρ :=
      le_of_mul_le_mul_left hle hpos
    have hnn : 0 ≤ᵐ[M.ρ] fun s => costToGo M π s - costToGo M πstar s :=
      Filter.Eventually.of_forall (fun s => sub_nonneg.2 (hopt.2 π hπ s))
    have hint := (ctg_int M π).sub (ctg_int M πstar)
    have h0 : ∫ s, (costToGo M π s - costToGo M πstar s) ∂M.ρ ≤ 0 := by
      rw [integral_sub (ctg_int M π) (ctg_int M πstar)]; linarith
    have := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 (le_antisymm h0 (integral_nonneg_of_ae hnn))
    filter_upwards [this] with s hs
    simpa [sub_eq_zero] using hs
  · intro h π' hπ'
    unfold loss
    have : ∫ s, costToGo M π s ∂M.ρ = ∫ s, costToGo M πstar s ∂M.ρ := integral_congr_ae h
    rw [this]
    refine mul_le_mul_of_nonneg_left (integral_mono (ctg_int M πstar) (ctg_int M π')
      (fun s => hopt.2 π' hπ' s)) hpos.le

end PGLandscape.FiniteHorizon

theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (πstar : PGLandscape.Closure.MPolicy S A) (hopt : PGLandscape.Closure.IsOptimal M πstar)
    (π : PGLandscape.Closure.MPolicy S A) (hπ : PGLandscape.Closure.IsFeasible M π) :
    (∀ π' : PGLandscape.Closure.MPolicy S A, PGLandscape.Closure.IsFeasible M π' → PGLandscape.Closure.loss M π ≤ PGLandscape.Closure.loss M π') ↔
      ∀ᵐ s ∂M.ρ, PGLandscape.Closure.costToGo M π s = PGLandscape.Closure.costToGo M πstar s :=
  PGLandscape.FiniteHorizon.main M πstar hopt π hπ
