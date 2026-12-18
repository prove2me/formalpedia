-- Prove2me | solution 1 for ShapleyFair.randomization_remark
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:38:29.333317+00:00
-- url     : https://prove2.me/submissions/162de270-7eec-4919-b8f1-f09cd991306c

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

open ShapleyFair MeasureTheory

private lemma closed_feasible {n m : ℕ} : IsClosed {x : Allocation n m | Feasible x} := by
  simp only [Feasible, IsAllocation, InCube, Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun e => ?_)
    (isClosed_iInter fun e => ?_)
  · exact IsClosed.inter (isClosed_le continuous_const (by fun_prop))
      (isClosed_le (by fun_prop) continuous_const)
  · exact isClosed_eq (by fun_prop) continuous_const

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (μ : Measure (Allocation n m)) [IsProbabilityMeasure μ]
    (hsupport : μ {x | Feasible x} = 1)
    (hintX : Integrable (fun x : Allocation n m => x) μ)
    (hintV : ∀ i, Integrable (fun x : Allocation n m => I.value i (x i)) μ) :
    let mean : Allocation n m := ∫ x, x ∂μ
    Feasible mean ∧
      (∀ i, I.value i (mean i) ≥ ∫ x, I.value i (x i) ∂μ) ∧
      (IsLinear I → ∀ i, I.value i (mean i) = ∫ x, I.value i (x i) ∂μ) ∧
      (∀ α : ℝ, 1 ≤ α →
        (∀ i, ∫ x, I.value i (x i) ∂μ ≥ shapleyValue I i / α) →
        IsSVF I α mean) := by
  intro mean
  have hae : ∀ᵐ x ∂μ, Feasible x :=
    (mem_ae_iff_prob_eq_one closed_feasible.measurableSet).mpr hsupport
  have cube (i : Fin n) : ∀ᵐ x ∂μ, x i ∈ bundleCube m := by
    filter_upwards [hae] with x hx
    exact ⟨fun e => (hx.1 i e).1, fun e => (hx.1 i e).2⟩
  have hmean (i : Fin n) : mean i = ∫ x, x i ∂μ :=
    eval_integral (f := fun x : Allocation n m => x) hintX.eval i
  have hcoord (i : Fin n) (e : Fin m) : mean i e = ∫ x, x i e ∂μ := by
    rw [hmean]
    exact eval_integral (f := fun x : Allocation n m => x i) (hintX.eval i).eval e
  have halloc : IsAllocation mean := by
    intro i
    have h : mean i ∈ bundleCube m := by
      rw [hmean]
      exact (hI.2 i).1.1.integral_mem isClosed_Icc (cube i) (hintX.eval i)
    exact fun e => ⟨h.1 e, h.2 e⟩
  have hJ (i : Fin n) : (∫ x, I.value i (x i) ∂μ) ≤ I.value i (mean i) := by
    rw [hmean]
    exact (hI.2 i).1.le_map_integral (hI.2 i).2.2 isClosed_Icc (cube i) (hintX.eval i) (hintV i)
  refine ⟨⟨halloc, ?_⟩, hJ, ?_, fun α ha h => ⟨ha, fun i => (h i).trans (hJ i)⟩⟩
  · intro e
    simp_rw [hcoord]
    rw [← integral_finsetSum _ (fun i _ => (hintX.eval i).eval e)]
    calc
      _ = ∫ _x, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun x hx => hx.2 e)
      _ = 1 := by simp
  · rintro ⟨a, _, ha⟩ i
    rw [ha i _ (halloc i)]
    have he : (fun x : Allocation n m => I.value i (x i)) =ᵐ[μ]
        fun x => ∑ e, x i e * a i e := hae.mono fun x hx => ha i _ (hx.1 i)
    rw [integral_congr_ae he, integral_finsetSum _
      (fun e _ => ((hintX.eval i).eval e).mul_const (a i e))]
    exact Finset.sum_congr rfl fun e _ => by rw [hcoord, integral_mul_const]
