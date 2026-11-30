-- Prove2me | solution 1 for GlobalTheory.FlatTypeOneOne.per_dflat_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:54.828899+00:00
-- url     : https://prove2.me/submissions/9a70f38c-4958-4c72-ad0a-22d74474a7c8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
import Theorems.hex_8e.hex_74.Thm_GlobalTheory_FlatTypeOneOne_per_flatOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatTypeOneOne
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatTypeOneOne
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ)
    {P : Pt E g} (hP : P ∈ cov B g) (t : Pt E g) :
    per (τ P.1) (dflat τ P (Complex.I • t)) = Complex.I • per (τ P.1) (dflat τ P t) := by
  by_cases hd : DifferentiableAt ℝ (flat τ) P
  swap
  · funext j
    simp [dflat, fderiv_zero_of_not_differentiableAt hd, per, Matrix.vecMul, dotProduct]
  have hF : HasFDerivAt (flat τ) (dflat τ P) P := hd.hasFDerivAt
  have hb : P.1 ∈ B := hP.1
  have hFk : ∀ k, HasFDerivAt (fun Q => (flat τ Q k : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj k).comp (dflat τ P))) P :=
    fun k => Complex.ofRealCLM.hasFDerivAt.comp P (hasFDerivAt_pi'.1 hF k)
  have hτd : ∀ i j, HasFDerivAt (fun Q : Pt E g => τ Q.1 i j)
      (((fderiv ℂ (fun b => τ b i j) P.1).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ E (Fin g → ℂ))) P := by
    intro i j
    have h1 : DifferentiableAt ℂ (fun b => τ b i j) P.1 :=
      (hτ.2.1 i j).differentiableAt (hτ.1.mem_nhds hb)
    exact (h1.hasFDerivAt.restrictScalars ℝ).comp P hasFDerivAt_fst
  funext j
  have hφ := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hFk (Sum.inl i)).fun_mul (hτd i j)).fun_add (hFk (Sum.inr j))
  have heq : (fun Q : Pt E g => Q.2 j) =ᶠ[nhds P] fun Q : Pt E g =>
      (∑ i, (flat τ Q (Sum.inl i) : ℂ) * τ Q.1 i j) + (flat τ Q (Sum.inr j) : ℂ) := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hτ.1.mem_nhds hb)] with Q hQ
    have := congrFun (per_flatOf (hτ.2.2 _ hQ) Q.2) j
    simpa [per, flat, Matrix.vecMul, dotProduct] using this.symm
  have hsnd : HasFDerivAt (fun Q : Pt E g => Q.2 j)
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (Fin g → ℂ))) P :=
    hasFDerivAt_pi'.1 hasFDerivAt_snd j
  have huniq := (hφ.congr_of_eventuallyEq heq).unique hsnd
  have h1 := congrArg (fun D => D t) huniq
  have h2 := congrArg (fun D => D (Complex.I • t)) huniq
  simp [Finset.sum_add_distrib] at h1 h2
  simp [per, Matrix.vecMul, dotProduct]
  have e : ∀ s : Pt E g, ∑ x, ((dflat τ P s (Sum.inl x) : ℝ) : ℂ) * τ P.1 x j =
      ∑ i, τ P.1 i j * ((dflat τ P s (Sum.inl i) : ℝ) : ℂ) :=
    fun s => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [mul_left_comm _ Complex.I, ← Finset.mul_sum] at h2
  rw [e, e]
  linear_combination h2 - Complex.I * h1
end GlobalTheory.FlatTypeOneOne
