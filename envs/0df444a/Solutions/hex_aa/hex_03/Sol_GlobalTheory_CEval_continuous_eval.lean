-- Prove2me | solution 1 for GlobalTheory.CEval.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:17:53.484714+00:00
-- url     : https://prove2.me/submissions/e4278ea5-c9a5-4e7c-8664-5edd0a870717

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Theorems.hex_ce.hex_4c.Thm_GlobalTheory_CEval_ext_of_cont
import Theorems.hex_39.hex_b8.Thm_GlobalTheory_CEval_exists_isEval
import Theorems.hex_40.hex_3d.Thm_GlobalTheory_CEval_eval_unique
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CEval
namespace GlobalTheory.CEval
theorem _root_.solution : ∀ (p : ℕ) (R A σ : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype σ] [IsAdicComplete (Ideal.span {(p : A)}) A] (x : σ → A), (∀ i, ∃ N : ℕ, (p : A) ∣ x i ^ N) → (∃! E : MvPowerSeries σ R →ₐ[R] A, IsEval p x E) ∧ ∀ E : MvPowerSeries σ R →ₐ[R] A, IsEval p x E → (∀ (τ : Type) [Fintype τ] (u : τ → MvPowerSeries σ R) (E' : MvPowerSeries τ R →ₐ[R] A), (∀ j, constantCoeff (u j) = 0) → IsEval p (fun j => E (u j)) E' → ∀ f, E (subst u f) = E' f) ∧ (∀ f, constantCoeff f = 0 → ∃ N : ℕ, (p : A) ∣ E f ^ N) ∧ ∀ (R' A' : Type) [CommRing R'] [CommRing A'] [Algebra R' A'] [IsHausdorff (Ideal.span {(p : A')}) A'] (r : R →+* R') (g : A →+* A') (E' : MvPowerSeries σ R' →ₐ[R'] A'), (∀ c, g (algebraMap R A c) = algebraMap R' A' (r c)) → IsEval p (fun i => g (x i)) E' → ∀ f, g (E f) = E' (map r f) := by
  intro p R A σ _ _ _ _ _ x hx
  refine ⟨?_, fun E hE => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨E, hE⟩ := exists_isEval (R := R) p x hx
    exact ⟨E, hE, fun E' hE' => eval_unique p x E' E hE' hE⟩
  · intro τ _ u E' hu hE' f
    have hs : HasSubst u := hasSubst_of_constantCoeff_zero hu
    rw [← coe_substAlgHom hs]
    exact ext_of_cont p ((E.comp (substAlgHom hs)).toRingHom) E'.toRingHom
      (fun c => by
        show E (substAlgHom hs (C c)) = E' (C c)
        rw [c_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes])
      (fun j => by
        show E (substAlgHom hs (X j)) = E' (X j)
        rw [substAlgHom_X, hE'.1])
      (fun m => by
        obtain ⟨N, hN⟩ := hE.2 m
        refine ⟨N, fun f hf => ?_⟩
        show (p : A) ^ m ∣ E (substAlgHom hs f)
        rw [coe_substAlgHom]
        refine hN _ fun α hα => coeff_of_lt_order ?_
        have h1 : (1 : ℕ∞) ≤ ⨅ j, (u j).order :=
          le_iInf fun j => one_le_order_iff_constCoeff_eq_zero.2 (hu j)
        have h2 : (N : ℕ∞) ≤ f.order := nat_le_order hf
        calc (α.degree : ℕ∞) < N := by exact_mod_cast hα
          _ = 1 * N := (one_mul _).symm
          _ ≤ (⨅ j, (u j).order) * f.order := mul_le_mul' h1 h2
          _ ≤ (subst u f).order := le_order_subst hs f)
      hE'.2 f
  · intro f hf
    obtain ⟨N, hN⟩ := hE.2 1
    refine ⟨N, ?_⟩
    rw [← map_pow]
    have := hN (f ^ N) fun α hα => coeff_of_lt_order
      ((by exact_mod_cast hα : (α.degree : ℕ∞) < N).trans_le
        (le_order_pow_of_constantCoeff_eq_zero N hf))
    rwa [pow_one] at this
  · intro R' A' _ _ _ _ r g E' hg hE' f
    exact ext_of_cont p (g.comp E.toRingHom) (E'.toRingHom.comp (map r))
      (fun c => by
        show g (E (C c)) = E' (map r (C c))
        rw [map_C, c_eq_algebraMap, c_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, hg])
      (fun i => by
        show g (E (X i)) = E' (map r (X i))
        rw [map_X, hE.1, hE'.1])
      (fun m => by
        obtain ⟨N, hN⟩ := hE.2 m
        exact ⟨N, fun f hf => by
          show (p : A') ^ m ∣ g (E f)
          have := map_dvd g (hN f hf)
          rwa [map_pow, map_natCast] at this⟩)
      (fun m => by
        obtain ⟨N, hN⟩ := hE'.2 m
        exact ⟨N, fun f hf => hN _ fun α hα => by rw [coeff_map, hf α hα, map_zero]⟩)
      f
end GlobalTheory.CEval
