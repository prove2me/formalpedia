-- Prove2me | solution 1 for RobustTrust.finite_worstCase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:51.036344+00:00
-- url     : https://prove2.me/submissions/5a0aeefb-dabc-410f-823c-66c3ec812484

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
open MeasureTheory ProbabilityTheory Set
namespace RobustTrust
set_option linter.unusedSectionVars false
variable {Ω : Type} [Fintype Ω]

lemma u_bdd' (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ) :
    BddAbove (range fun a => |D.u a ω θ|) :=
  (isCompact_range (continuous_abs.comp (hD.2.2.2.1 ω θ))).bddAbove

lemma inner_bound' (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (ν : Measure D.A)
    [IsProbabilityMeasure ν] (θ : D.Θ) : ‖∫ a, D.u a ω θ ∂ν‖ ≤ ⨆ a, |D.u a ω θ| := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun a => D.u a ω θ)
    (C := ⨆ a, |D.u a ω θ|) (Filter.Eventually.of_forall fun a => le_ciSup (u_bdd' D hD ω θ) a)
  simpa using this

lemma stratProfile_measurable (D : DecisionProblem Ω) (hD : D.IsAdmissible) (σ : AgentStrat D) :
    Measurable (stratProfile D σ) := by
  haveI := σ.2
  rw [measurable_pi_iff]
  intro ω
  haveI := hD.2.1 ω
  have h1 : StronglyMeasurable (fun p : Belief Ω × D.Θ => ∫ a, D.u a ω p.2 ∂(σ.1 p)) := by
    apply StronglyMeasurable.integral_kernel_prod_right
      (f := fun (p : Belief Ω × D.Θ) (a : D.A) => D.u a ω p.2)
    apply Measurable.stronglyMeasurable
    exact (hD.2.2.1 ω).comp (measurable_snd.prodMk (measurable_fst.snd))
  have h2 := StronglyMeasurable.integral_kernel_prod_right (κ := Kernel.const (Belief Ω) (D.f ω))
    (f := fun m θ => ∫ a, D.u a ω θ ∂(σ.1 (m, θ))) h1
  simpa [stratProfile, payoffProfile, privAt] using h2.measurable

lemma stratProfile_bound (D : DecisionProblem Ω) (hD : D.IsAdmissible) (σ : AgentStrat D)
    (m : Belief Ω) (ω : Ω) : |stratProfile D σ m ω| ≤ ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω) := by
  haveI := σ.2
  simp only [stratProfile, payoffProfile, privAt]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hD.2.2.2.2 ω) (Filter.Eventually.of_forall fun θ => ?_)
  exact inner_bound' D hD ω _ θ

lemma integral_finiteTau {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hτ : ∀ i, 0 ≤ τw i)
    (F : Belief Ω → ℝ) : ∫ s, F s ∂(finiteTau μs τw) = ∑ i, τw i * F (μs i) := by
  unfold finiteTau
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl; intro i _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hτ i), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma measurable_ite_finite {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (S : Set X) (hS : S.Finite) (h g : X → Y) (hg : Measurable g) :
    Measurable (fun x => @ite _ (x ∈ S) (Classical.propDecidable _) (h x) (g x)) := by
  intro B hB
  have : (fun x => @ite _ (x ∈ S) (Classical.propDecidable _) (h x) (g x)) ⁻¹' B =
      {x | x ∈ S ∧ h x ∈ B} ∪ (Sᶜ ∩ g ⁻¹' B) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [this]
  exact ((hS.subset fun x hx => hx.1).measurableSet).union (hS.measurableSet.compl.inter (hg hB))

lemma dot_bound (μ : Belief Ω) (w : Ω → ℝ) (B : Ω → ℝ) (h : ∀ ω, |w ω| ≤ B ω) :
    |dot μ.1 w| ≤ ∑ ω, B ω := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (μ.2.1 ω)]
  have h1 : μ.1 ω ≤ 1 := by
    rw [← μ.2.2]; exact Finset.single_le_sum (fun ω _ => μ.2.1 ω) (Finset.mem_univ ω)
  have h0 : 0 ≤ B ω := (abs_nonneg _).trans (h ω)
  calc μ.1 ω * |w ω| ≤ 1 * B ω := mul_le_mul h1 (h ω) (abs_nonneg _) zero_le_one
    _ = B ω := one_mul _

theorem finite_worstCase_proof (D : DecisionProblem Ω) (hD : D.IsAdmissible) {I : ℕ}
    (μs : Fin I → Belief Ω) (τw : Fin I → ℝ) (hτ : ∀ i, 0 ≤ τw i) (α : ℝ)
    (hα : α ∈ Icc (0 : ℝ) 1) (σ : AgentStrat D) :
    worstCase D (finiteTau μs τw) α σ = ∑ i, τw i * (α * dot (μs i).1 (stratProfile D σ (μs i)) +
      (1 - α) * ⨅ m, dot (μs i).1 (stratProfile D σ m)) := by
  classical
  set g := stratProfile D σ
  set Bs := ∑ ω, ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω)
  have hb : ∀ (s m : Belief Ω), |dot s.1 (g m)| ≤ Bs := fun s m =>
    dot_bound s _ _ (fun ω => stratProfile_bound D hD σ m ω)
  have hbdd : ∀ s : Belief Ω, BddBelow (range fun m => dot s.1 (g m)) := fun s =>
    ⟨-Bs, by rintro _ ⟨m, rfl⟩; linarith [abs_le.1 (hb s m)]⟩
  have hgm : Measurable g := stratProfile_measurable D hD σ
  have hdm : ∀ s : Belief Ω, Measurable fun m => dot s.1 (g m) := by
    intro s; unfold dot
    exact Finset.measurable_sum _ fun ω _ => measurable_const.mul ((measurable_pi_apply ω).comp hgm)
  have hV : ∀ β : ReportStrat Ω, payoffV D (finiteTau μs τw) α β σ =
      α * ∑ i, τw i * dot (μs i).1 (g (μs i)) +
        (1 - α) * ∑ i, τw i * ∫ m, dot (μs i).1 (g m) ∂(β.1 (μs i)) := by
    intro β; unfold payoffV
    rw [integral_finiteTau μs τw hτ, integral_finiteTau μs τw hτ]
  set Φ := ∑ i, τw i * (α * dot (μs i).1 (g (μs i)) + (1 - α) * ⨅ m, dot (μs i).1 (g m))
  have hΦ : ∀ β : ReportStrat Ω, Φ ≤ payoffV D (finiteTau μs τw) α β σ := by
    intro β
    haveI := β.2
    rw [hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    have hint : (⨅ m, dot (μs i).1 (g m)) ≤ ∫ m, dot (μs i).1 (g m) ∂(β.1 (μs i)) := by
      have hI : Integrable (fun m => dot (μs i).1 (g m)) (β.1 (μs i)) :=
        Integrable.of_bound (hdm _).aestronglyMeasurable Bs
          (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hb _ m)
      calc (⨅ m, dot (μs i).1 (g m)) = ∫ _m, (⨅ m, dot (μs i).1 (g m)) ∂(β.1 (μs i)) := by simp
        _ ≤ _ := integral_mono (integrable_const _) hI fun m => ciInf_le (hbdd _) m
    have h1 : 0 ≤ 1 - α := by linarith [hα.2]
    nlinarith [mul_le_mul_of_nonneg_left hint (mul_nonneg h1 (hτ i))]
  haveI : Nonempty (ReportStrat Ω) := ⟨⟨Kernel.id, inferInstance⟩⟩
  apply le_antisymm
  · -- upper bound via ε-optimal deterministic strategies
    have hlow : BddBelow (range fun β : ReportStrat Ω => payoffV D (finiteTau μs τw) α β σ) :=
      ⟨Φ, by rintro _ ⟨β, rfl⟩; exact hΦ β⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hT0 : 0 ≤ ∑ i, τw i := Finset.sum_nonneg fun i _ => hτ i
    set ε' := ε / (1 + ∑ i, τw i) with hε'
    have hε'0 : 0 < ε' := div_pos hε (by linarith)
    have hex : ∀ i, ∃ m, dot (μs i).1 (g m) < (⨅ m', dot (μs i).1 (g m')) + ε' := fun i => by
      haveI : Nonempty (Belief Ω) := ⟨μs i⟩
      exact exists_lt_of_ciInf_lt (by linarith)
    choose c₀ hc₀ using hex
    let S : Set (Belief Ω) := range μs
    let c₁ : Belief Ω → Belief Ω := fun s => if h : s ∈ S then c₀ h.choose else s
    let c : Belief Ω → Belief Ω := fun s => @ite _ (s ∈ S) (Classical.propDecidable _) (c₁ s) s
    have hc : Measurable c := measurable_ite_finite S (finite_range μs) c₁ id measurable_id
    let β : ReportStrat Ω := ⟨Kernel.deterministic c hc, inferInstance⟩
    have hβ : payoffV D (finiteTau μs τw) α β σ ≤ Φ + ε := by
      rw [hV]
      have e : ∀ i, ∫ m, dot (μs i).1 (g m) ∂(β.1 (μs i)) ≤ (⨅ m', dot (μs i).1 (g m')) + ε' := by
        intro i
        have hmem : μs i ∈ S := ⟨i, rfl⟩
        simp only [β, Kernel.deterministic_apply, c, c₁]
        rw [integral_dirac]
        simp only [hmem, if_true]
        have hch : μs hmem.choose = μs i := hmem.choose_spec
        have := hc₀ hmem.choose
        rw [hch] at this
        exact this.le
      have hle : ∑ i, τw i * ∫ m, dot (μs i).1 (g m) ∂(β.1 (μs i)) ≤
          ∑ i, τw i * (⨅ m, dot (μs i).1 (g m)) + ε' * ∑ i, τw i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro i _
        nlinarith [e i, hτ i]
      have h1 : 0 ≤ 1 - α := by linarith [hα.2]
      have hε'le : ε' * ∑ i, τw i ≤ ε := by
        rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      have hΦe : Φ = α * ∑ i, τw i * dot (μs i).1 (g (μs i)) +
          (1 - α) * ∑ i, τw i * (⨅ m, dot (μs i).1 (g m)) := by
        simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hΦe]
      nlinarith [mul_le_mul_of_nonneg_left hle h1, mul_le_mul_of_nonneg_left hε'le h1, hα.1]
    exact (ciInf_le hlow β).trans hβ
  · exact le_ciInf hΦ

end RobustTrust

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    (∀ σ : AgentStrat D, Measurable (stratProfile D σ)) ∧
      (∀ (σ : AgentStrat D) (m : Belief Ω) (ω : Ω),
        |stratProfile D σ m ω| ≤ ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω)) ∧
      ∀ {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ), (∀ i, 0 ≤ τw i) →
        ∀ α ∈ Icc (0 : ℝ) 1, ∀ σ : AgentStrat D,
          worstCase D (finiteTau μs τw) α σ =
            ∑ i, τw i * (α * dot (μs i).1 (stratProfile D σ (μs i)) +
              (1 - α) * ⨅ m, dot (μs i).1 (stratProfile D σ m)) :=
  ⟨fun σ => stratProfile_measurable D hD σ, fun σ m ω => stratProfile_bound D hD σ m ω,
    fun μs τw hτ α hα σ => finite_worstCase_proof D hD μs τw hτ α hα σ⟩
