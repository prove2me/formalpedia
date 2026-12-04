-- Prove2me | solution 1 for GlobalTheory.ExpChoice.exists_exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:25:23.310607+00:00
-- url     : https://prove2.me/submissions/3c4f3d6c-4a22-494f-9a22-82ee14d110ea

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_d8.hex_9b.Thm_GlobalTheory_ExpChoice_unitAt_zpow
import Theorems.hex_73.hex_59.Thm_GlobalTheory_ExpChoice_finite_dvr_notMem
import Theorems.hex_48.hex_d0.Thm_GlobalTheory_ExpChoice_exists_dvr_notMem
import Theorems.hex_70.hex_18.Thm_GlobalTheory_ExpChoice_zpow_exponent_identity
import Theorems.hex_2a.hex_5a.Thm_GlobalTheory_ExpChoice_point_data
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory.ExpChoice
namespace GlobalTheory.ExpChoice
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X],
  (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
  ∀ (π : Γ(X, ⊤)), genericPoint X ∈ X.basicOpen π → (∃ z : X, z ∉ X.basicOpen π) →
  ∀ (L : LB X) (τ : L.ι → X.functionFieldˣ), L.IsLB → IsRatSec L τ →
    (∀ (i : L.ι) (z : X), z ∈ L.U i → z ∈ X.basicOpen π → UnitAt z (τ i : X.functionField)) →
    ∃ (M : ℕ) (n : ℤ) (x₀ : X), 1 ≤ M ∧ x₀ ∉ X.basicOpen π ∧
      (∀ (i : L.ι) (z : X), z ∈ L.U i → IsDiscreteValuationRing (X.presheaf.stalk z) →
        RegAt z (fnOf ⊤ trivial π ^ n * ((τ i : X.functionField) ^ M)⁻¹)) ∧
      (∀ i : L.ι, x₀ ∈ L.U i → UnitAt x₀ (fnOf ⊤ trivial π ^ n * ((τ i : X.functionField) ^ M)⁻¹)) := by
  intro X _ _ _ hN π hπ ⟨z₀, hz₀⟩ L τ hL hr hτ
  have hπ0 : fnOf ⊤ trivial π ≠ 0 :=
    ((unitAt_fnOf_iff (show genericPoint X ∈ (⊤ : X.Opens) from trivial) trivial π).2 hπ).ne_zero
  set S : Set X := {z | z ∉ X.basicOpen π ∧ IsDiscreteValuationRing (X.presheaf.stalk z)} with hSdef
  have hS : S.Finite := finite_dvr_notMem π hπ
  have hne : S.Nonempty := exists_dvr_notMem hN π hπ hz₀
  have data : ∀ z ∈ S, ∃ (p : X.functionField) (m t : ℤ), p ≠ 0 ∧ 1 ≤ m ∧
      (∀ u, UnitAt z u → ∀ k : ℤ, RegAt z (u * p ^ k) ↔ 0 ≤ k) ∧
      (∃ u, UnitAt z u ∧ fnOf ⊤ trivial π = u * p ^ m) ∧
      ∀ i, z ∈ L.U i → ∃ v, UnitAt z v ∧ (τ i : X.functionField) = v * p ^ t := fun z hz => by
    haveI := hz.2
    exact point_data π hπ0 hz.1 L τ hL hr
  choose! p m t hp hm hreg hπrep hτrep using data
  obtain ⟨x₀, hx₀, hmax⟩ := Set.exists_max_image S (fun z => (t z : ℚ) / (m z)) hS hne
  have hM : (((m x₀).toNat : ℕ) : ℤ) = m x₀ := Int.toNat_of_nonneg (by linarith [hm x₀ hx₀])
  have key : ∀ z ∈ S, ∀ i, z ∈ L.U i → ∃ u, UnitAt z u ∧
      fnOf ⊤ trivial π ^ t x₀ * ((τ i : X.functionField) ^ (m x₀).toNat)⁻¹ =
        u * p z ^ (m z * t x₀ - t z * m x₀) := by
    intro z hz i hi
    obtain ⟨u, hu, e1⟩ := hπrep z hz
    obtain ⟨v, hv, e2⟩ := hτrep z hz i hi
    refine ⟨u ^ t x₀ * (v ^ ((m x₀).toNat : ℤ))⁻¹,
      (unitAt_zpow hu _).mul (unitAt_zpow hv _).inv, ?_⟩
    rw [e1, e2, zpow_exponent_identity (hp z hz), hM]
  refine ⟨(m x₀).toNat, t x₀, x₀, by have := hm x₀ hx₀; omega, hx₀.1, ?_, ?_⟩
  · intro i z hi hdvr
    by_cases hzb : z ∈ X.basicOpen π
    · have h1 := (unitAt_fnOf_iff (show z ∈ (⊤ : X.Opens) from trivial) trivial π).2 hzb
      have h2 := unitAt_zpow (hτ i z hi hzb) ((m x₀).toNat : ℤ)
      rw [zpow_natCast] at h2
      exact ((unitAt_zpow h1 _).mul h2.inv).regAt
    · have hz : z ∈ S := ⟨hzb, hdvr⟩
      obtain ⟨u, hu, e⟩ := key z hz i hi
      rw [e, hreg z hz u hu]
      have h := hmax z hz
      have hmz : (0 : ℚ) < m z := by exact_mod_cast (hm z hz)
      have hm0 : (0 : ℚ) < m x₀ := by exact_mod_cast (hm x₀ hx₀)
      rw [div_le_div_iff₀ hmz hm0] at h
      have h' : t z * m x₀ ≤ t x₀ * m z := by exact_mod_cast h
      linarith
  · intro i hi
    obtain ⟨u, hu, e⟩ := key x₀ hx₀ i hi
    rw [e, mul_comm (m x₀) (t x₀), sub_self, zpow_zero, mul_one]
    exact hu
end GlobalTheory.ExpChoice
