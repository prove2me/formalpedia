-- Prove2me | solution 1 for GlobalTheory.exists_notMem_finite_away_of_finite_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:25:52.95382+00:00
-- url     : https://prove2.me/submissions/72e7204c-3c9f-4e68-a051-9a4666450d7d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpreadsOutFromLocalizationAtPrime
import Theorems.hex_f5.hex_ab.Thm_GlobalTheory_exists_smul_isIntegral_of_isIntegral_one_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (B : Type) [CommRing B] [Algebra R B] [Algebra.FiniteType R B], Module.Finite (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[R] B) → ∃ r : R, r ∉ q.asIdeal ∧ Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] B) := by
  intro R _ q B _ _ hft hfin
  classical
  obtain ⟨S, hS⟩ := hft.out
  have key : ∀ b : B, ∃ s ∈ q.asIdeal.primeCompl, IsIntegral R (s • b) := fun b =>
    exists_smul_isIntegral_of_isIntegral_one_tmul q.asIdeal.primeCompl
      (Localization.AtPrime q.asIdeal) b (Algebra.IsIntegral.isIntegral _)
  choose s hs hint using key
  have hr : ∏ b ∈ S, s b ∈ q.asIdeal.primeCompl := Submonoid.prod_mem _ fun b _ => hs b
  refine ⟨∏ b ∈ S, s b, hr, ?_⟩
  set r := ∏ b ∈ S, s b with hrdef
  let A := Localization.Away r
  have hint' : ∀ b ∈ S, IsIntegral A ((1 : A) ⊗ₜ[R] b) := by
    intro b hb
    have hu : IsUnit (algebraMap R A (s b)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem s hb))
        (IsLocalization.Away.algebraMap_isUnit r)
    obtain ⟨u, hu⟩ := hu
    have h1 : IsIntegral R ((1 : A) ⊗ₜ[R] (s b • b)) :=
      (hint b).map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B))
    have h2 : IsIntegral A ((1 : A) ⊗ₜ[R] (s b • b)) := h1.tower_top
    have e : (1 : A) ⊗ₜ[R] b = (↑u⁻¹ : A) • ((1 : A) ⊗ₜ[R] (s b • b)) := by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul A (s b), ← hu, smul_smul]
      simp
    rw [e]
    exact h2.smul _
  have hall : ∀ b : B, IsIntegral A ((1 : A) ⊗ₜ[R] b) := by
    intro b
    have hb : b ∈ Algebra.adjoin R (S : Set B) := by rw [hS]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact hint' x hx
    | algebraMap x =>
      exact ((isIntegral_algebraMap (R := R) (A := B) (x := x)).map
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B))).tower_top
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact hx.add hy
    | mul x y _ _ hx hy =>
      have := hx.mul hy
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
  haveI : Algebra.IsIntegral A (A ⊗[R] B) := ⟨fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul a b =>
      have := (hall b).smul a
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
    | add x y hx hy => exact hx.add hy⟩
  exact Algebra.IsIntegral.finite
end GlobalTheory
