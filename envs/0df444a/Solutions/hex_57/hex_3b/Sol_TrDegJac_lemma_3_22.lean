-- Prove2me | solution 1 for TrDegJac.lemma_3_22
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:26:27.702823+00:00
-- url     : https://prove2.me/submissions/ace72433-9939-4b33-bc3b-e767f878e843

import Mathlib
import Definitions.hex_4f.hex_e7.Def_TrDegJac_RatFn
import Definitions.hex_ce.hex_e9.Def_TrDegJac_adjoinFamily
import Definitions.hex_ec.hex_a5.Def_TrDegJac_evalCombination

set_option autoImplicit false

open TrDegJac

theorem solution {F : Type*} [Field F] {n m : ℕ} (f : Fin n → MvPolynomial (Fin n) F)
    (hf : AlgebraicIndependent F f) (g : Fin m → MvPolynomial (Fin n) F)
    (V : Submodule F (Fin m → MvPolynomial (Fin n) F)) (hV : FiniteDimensional F V)
    (hdim : Module.finrank F (V.map (evalCombination f g)) < Module.finrank F V) :
    ¬ LinearIndependent (adjoinFamily f) (fun i => toRatFn (g i)) := by
  intro hlin
  -- a nonzero element of `V` in the kernel of `φ`
  have hex : ∃ A ∈ V, A ≠ 0 ∧ evalCombination f g A = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective ((evalCombination f g).domRestrict V) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx0
      exact hcon x x.2 (fun h => hx0 (Subtype.ext h)) hx
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_domRestrict] at h1
    omega
  obtain ⟨A, hAV, hA0, hφA⟩ := hex
  set K := adjoinFamily f
  let y : Fin n → K := fun i => ⟨toRatFn (f i), IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let c : Fin m → K := fun i => MvPolynomial.aeval y (A i)
  have hc : ∀ i, (c i : RatFn F n) = toRatFn (MvPolynomial.aeval f (A i)) := by
    intro i
    have h1 : ((c i : K) : RatFn F n) = (K.val) (MvPolynomial.aeval y (A i)) := rfl
    rw [h1, MvPolynomial.comp_aeval_apply]
    have h2 : (fun j => (K.val : K →ₐ[F] RatFn F n) (y j)) =
        algebraMap (MvPolynomial (Fin n) F) (RatFn F n) ∘ f := by
      funext j; rfl
    rw [h2, MvPolynomial.aeval_algebraMap_apply]
  have hsum : ∑ i, c i • toRatFn (g i) = 0 := by
    have h1 : ∀ i, c i • toRatFn (g i) = toRatFn (MvPolynomial.aeval f (A i) * g i) := by
      intro i
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hc i, ← map_mul]
    simp_rw [h1]
    rw [← map_sum]
    have h2 : ∑ i, MvPolynomial.aeval f (A i) * g i = evalCombination f g A := rfl
    rw [h2, hφA, map_zero]
  have hall := (Fintype.linearIndependent_iff.mp hlin) c hsum
  apply hA0
  funext i
  have h1 : toRatFn (MvPolynomial.aeval f (A i)) = 0 := by
    rw [← hc i, hall i]; rfl
  have h2 : MvPolynomial.aeval f (A i) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin n) F) (RatFn F n) (by simpa using h1)
  exact hf (by simpa using h2)
