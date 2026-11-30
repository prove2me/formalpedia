-- Prove2me | solution 1 for GlobalTheory.LengthCokernelFinrank.length_coker_eq_addVal_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:36:37.720348+00:00
-- url     : https://prove2.me/submissions/9c414bfc-17fc-4b35-b8fb-c7315b0afbf2

import Mathlib
import Definitions.hex_63.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthEqTopOfFinrankNeZero
import Theorems.hex_b7.hex_6c.Thm_GlobalTheory_LengthCokernelFinrank_addVal_prod
import Theorems.hex_7d.hex_33.Thm_GlobalTheory_LengthCokernelFinrank_length_eq_top_of_finrank_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.LengthCokernelFinrank
open Module Submodule IsDiscreteValuationRing
variable {R : Type u_1} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {M : Type u_2} [AddCommGroup M] [Module R M]
namespace GlobalTheory.LengthCokernelFinrank
theorem _root_.solution [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) :
    Module.length R (M ⧸ LinearMap.range f) = addVal R (LinearMap.det f) := by
  classical
  by_cases hk : LinearMap.ker f = ⊥
  · have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hk
    set N := LinearMap.range f with hN
    let e : M ≃ₗ[R] N := LinearEquiv.ofInjective f hinj
    let b := Module.Free.chooseBasis R M
    have h : finrank R N = finrank R M := e.symm.finrank_eq
    let a := smithNormalFormCoeffs b h
    let b' := smithNormalFormTopBasis b h
    let ab := smithNormalFormBotBasis b h
    let e' : M ≃ₗ[R] N := b'.equiv ab (Equiv.refl _)
    let g : M →ₗ[R] M := N.subtype ∘ₗ (e' : M →ₗ[R] N)
    have hf : f = N.subtype ∘ₗ (e : M →ₗ[R] N) := by
      ext x
      rfl
    have hassoc : Associated (LinearMap.det f) (LinearMap.det g) := by
      have := LinearMap.associated_det_comp_equiv N.subtype e e'
      rwa [← hf] at this
    have hg : ∀ i, g (b' i) = a i • b' i := by
      intro i
      have : e' (b' i) = ab i := by simp [e']
      change ((e' (b' i) : N) : M) = _
      rw [this]
      exact smithNormalFormBotBasis_def b h i
    have hmat : LinearMap.toMatrix b' b' g = Matrix.diagonal a := by
      ext i j
      rw [LinearMap.toMatrix_apply, hg, map_smul, Basis.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Matrix.diagonal_apply, Finsupp.single_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    have hdet : LinearMap.det g = ∏ i, a i := by
      rw [← LinearMap.det_toMatrix b', hmat, Matrix.det_diagonal]
    rw [(addVal_eq_iff_associated _ _).mpr hassoc, hdet, addVal_prod,
      (quotientEquivPiSpan N b h).length_eq, Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun i _ => Ring.ord_eq_addVal (a i)
  · rw [LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk, addVal_zero]
    apply length_eq_top_of_finrank_ne_zero
    intro h0
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
    rw [(LinearMap.quotKerEquivRange f).finrank_eq] at h2
    have h3 : finrank R (LinearMap.ker f) = 0 := by omega
    exact hk (Submodule.finrank_eq_zero.mp h3)
end GlobalTheory.LengthCokernelFinrank
