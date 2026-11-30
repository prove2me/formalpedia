-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.linIndep_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:48:35.095874+00:00
-- url     : https://prove2.me/submissions/c817a160-5b83-4db0-bda5-c53a0e001492

import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
import Definitions.hex_c2.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LinIndepOfOrth
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame

section
variable {A : Type} [AddCommGroup A] [Module ℂ A] {C : Submodule ℂ A} {ip : A → A → ℂ}

theorem aux_right (hp : PeterssonHilbertSpace.IsHermPos C ip) (x : C) :
    ∃ f : C →ₗ[ℂ] ℂ, ∀ y : C, f y = ip x y := by
  refine ⟨{ toFun := fun y => ip x y, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro y y'
    have h := hp.add y y' x
    have h' := congrArg (starRingEnd ℂ) h
    rw [map_add] at h'
    have e1 : starRingEnd ℂ (ip ((y : A) + y') x) = ip x ((y + y' : C) : A) := hp.herm (y + y') x
    rw [e1, hp.herm y x, hp.herm y' x] at h'
    exact h'
  · intro s y
    have h := hp.smul s y x
    have h' := congrArg (starRingEnd ℂ) h
    rw [map_mul, Complex.conj_conj] at h'
    have e1 : starRingEnd ℂ (ip (s • (y : A)) x) = ip x ((s • y : C) : A) := hp.herm (s • y) x
    rw [e1, hp.herm y x] at h'
    exact h'

theorem aux_zero (hp : PeterssonHilbertSpace.IsHermPos C ip) (x : C) (h : ip x x = 0) : x = 0 := by
  by_contra hx
  have := hp.pos x hx
  rw [h] at this
  exact lt_irrefl _ this
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {A : Type} [AddCommGroup A] [Module ℂ A]
theorem _root_.solution {C : Submodule ℂ A} {ip : A → A → ℂ} (hp : PeterssonHilbertSpace.IsHermPos C ip) {ι : Type} (x : ι → C)
    (hx : ∀ i, x i ≠ 0) (horth : ∀ i j, i ≠ j → ip (x i) (x j) = 0) : LinearIndependent ℂ x  := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  obtain ⟨f, hf⟩ := aux_right hp (x j)
  have h := congrArg f hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hj] at h
  · rw [map_smul, smul_eq_mul, hf] at h
    exact (mul_eq_zero.mp h).resolve_right fun e => hx j (aux_zero hp _ e)
  · intro i _ hij
    rw [map_smul, hf, horth j i hij.symm, smul_zero]

