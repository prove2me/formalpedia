-- Prove2me | solution 1 for WitnessExpansion.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:49:04.365175+00:00
-- url     : https://prove2.me/submissions/74dd99ed-0fcd-49d9-9b53-f5bcc9657da2

import Mathlib
import Definitions.hex_f4.hex_66.Def_WitnessExpansion_Coherence

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

/-- the closed set of diagonal unitaries -/
def diagSet (d : ℕ) : Set (unitaryGroup (Fin d) ℂ) :=
  {U | ∀ j k : Fin d, j ≠ k → (U : Matrix (Fin d) (Fin d) ℂ) j k = 0}

theorem diagSet_closed (d : ℕ) : IsClosed (diagSet d) := by
  have : diagSet d = ⋂ j : Fin d, ⋂ k : Fin d, ⋂ (_ : j ≠ k),
      {U : unitaryGroup (Fin d) ℂ | (U : Matrix (Fin d) (Fin d) ℂ) j k = 0} := by
    ext U; simp [diagSet]
  rw [this]
  refine isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_subtype_val.matrix_elem j k) continuous_const

theorem diagU_mem (d : ℕ) (θ : Fin d → ℝ) : ∀ j k : Fin d, j ≠ k → diagU d θ j k = 0 := by
  intro j k h; simp [diagU, Matrix.diagonal_apply_ne _ h]

def diagSub (d : ℕ) : Subgroup (unitaryGroup (Fin d) ℂ) where
  carrier := diagSet d
  mul_mem' := by
    intro U V hU hV j k hjk
    show ((U : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ)) j k = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : j = l
    · subst h; simp [hV j k hjk]
    · simp [hU j l h]
  one_mem' := by
    intro j k hjk; simp [Matrix.one_apply_ne hjk]
  inv_mem' := by
    intro U hU j k hjk
    have : ((U⁻¹ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = star (U : Matrix (Fin d) (Fin d) ℂ) := rfl
    rw [this]
    simp [Matrix.star_apply, hU k j (Ne.symm hjk)]

theorem group_sub_diagSet (d : ℕ) : (diagUnitaries d : Set (unitaryGroup (Fin d) ℂ)) ⊆ diagSet d := by
  have : diagUnitaries d ≤ diagSub d := by
    unfold diagUnitaries
    rw [Subgroup.closure_le]
    rintro U ⟨θ, hθ⟩
    intro j k hjk
    rw [hθ]; exact diagU_mem d θ j k hjk
  exact fun U hU => this hU

theorem closure_sub_diagSet (d : ℕ) :
    ∀ U : (diagUnitaries d).topologicalClosure, (U : unitaryGroup (Fin d) ℂ) ∈ diagSet d := by
  intro U
  have h : ((diagUnitaries d).topologicalClosure : Set _) ⊆ diagSet d := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal (group_sub_diagSet d) (diagSet_closed d)
  exact h U.2

theorem wexp_one (d : ℕ) (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ ∈ incoherent d)
    (U : unitaryGroup (Fin d) ℂ) (hU : U ∈ diagSet d) : wexp (xiStd d) U σ = 1 := by
  obtain ⟨⟨_, htr⟩, hd⟩ := hσ
  have hUd : (U : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun j => (U : Matrix (Fin d) (Fin d) ℂ) j j) :=
    by
      ext a b
      by_cases h : a = b
      · subst h; simp
      · rw [hU a b h]; simp [Matrix.diagonal_apply_ne _ h]
  have hσd : σ = Matrix.diagonal (fun j => σ j j) := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · rw [hd a b h]; simp [Matrix.diagonal_apply_ne _ h]
  have hUU : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hxi : (star (U : Matrix (Fin d) (Fin d) ℂ) * xiOp d * (U : Matrix (Fin d) (Fin d) ℂ) * σ).trace = 0 := by
    rw [hUd, hσd]
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul, mul_diagonal, trace, diag_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [xiOp]
  unfold wexp xiStd
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.one_mul, Matrix.trace_sub, hxi, htr]
  simp

instance haarProb_prob (d : ℕ) : IsProbabilityMeasure (haarProb (diagUnitaries d)) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ]
  simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (diagUnitaries d).topologicalClosure))

theorem ae_diag (d : ℕ) : ∀ᵐ U ∂(haarProb (diagUnitaries d)), U ∈ diagSet d := by
  unfold haarProb
  exact (ae_map_iff continuous_subtype_val.aemeasurable (diagSet_closed d).measurableSet).mpr
    (Filter.Eventually.of_forall (closure_sub_diagSet d))

theorem norm_eq (d : ℕ) (α : ℝ) (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ ∈ incoherent d) :
    weNormR (xiStd d) (diagUnitaries d) α σ = 1 := by
  unfold weNormR weMomentR
  have : ∫ U, (wexp (xiStd d) U σ) ^ α ∂(haarProb (diagUnitaries d)) = 1 := by
    have h : ∀ᵐ U ∂(haarProb (diagUnitaries d)), (wexp (xiStd d) U σ) ^ α = 1 := by
      filter_upwards [ae_diag d] with U hU
      rw [wexp_one d σ hσ U hU]; simp
    rw [integral_congr_ae h]; simp
  rw [this]; simp

theorem main (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα : 1 ≤ α) :
    (∀ σ ∈ incoherent d, weNormR (xiStd d) (diagUnitaries d) α σ = 1) ∧
    weThresholdR (xiStd d) (diagUnitaries d) α (incoherent d) = 1 := by
  refine ⟨fun σ hσ => norm_eq d α σ hσ, ?_⟩
  have hne : (incoherent d).Nonempty := by
    have : NeZero d := ⟨by omega⟩
    refine ⟨Matrix.diagonal (fun j => if j = 0 then 1 else 0), ?_, ?_⟩
    · refine ⟨?_, by simp [Matrix.trace]⟩
      exact Matrix.PosSemidef.diagonal (fun j => by split_ifs <;> simp)
    · intro j k h; simp [Matrix.diagonal_apply_ne _ h]
  unfold weThresholdR
  have : (fun σ => weNormR (xiStd d) (diagUnitaries d) α σ) '' (incoherent d) = {1} := by
    ext x; constructor
    · rintro ⟨σ, hσ, rfl⟩; exact norm_eq d α σ hσ
    · intro hx; obtain ⟨σ, hσ⟩ := hne
      exact ⟨σ, hσ, by simp only []; rw [norm_eq d α σ hσ]; exact hx.symm⟩
  rw [this, csSup_singleton]

end WitnessExpansion

theorem solution (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα : 1 ≤ α) :
    (∀ σ ∈ WitnessExpansion.incoherent d, WitnessExpansion.weNormR (WitnessExpansion.xiStd d) (WitnessExpansion.diagUnitaries d) α σ = 1) ∧
    WitnessExpansion.weThresholdR (WitnessExpansion.xiStd d) (WitnessExpansion.diagUnitaries d) α (WitnessExpansion.incoherent d) = 1 :=
  WitnessExpansion.main d hd α hα
