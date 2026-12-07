-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WIdeal_proof_86c31c8b2c80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:06.031158+00:00
-- url     : https://prove2.me/submissions/1886ae22-06e1-4d46-a125-1b14616ddb99

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_4c.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealField
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
import Theorems.hex_d4.hex_27.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_span_1440386488ed
import Theorems.hex_16.hex_84.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_mul_3413eb9face3
import Theorems.hex_7e.hex_33.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_wIdealAt_prime_3ab781b53f60
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Global_Elliptic_exists_lattice_mul
import Theorems.hex_5f.hex_6a.Thm_GroundTheory_Global_Quadratic_places_of_discr_neg
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace WIdeal
theorem _root_.solution [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
    (hC : WCocycle.Statement S) (hU : WUnitOffPrime.Statement S) : WIdeal.Statement S := by
  have : IsTotallyComplex K := by
    have hd : discr K < 0 := by
      rw [S.discr_eq]
      exact neg_neg_of_pos (by exact_mod_cast S.prime.pos)
    exact nrRealPlaces_eq_zero_iff.1 (Quadratic.places_of_discr_neg K hd).1
  intro σ L hL 𝔞
  suffices H : ∀ I : Ideal (𝓞 K), ∀ hI : I ≠ 0, ∀ L : PeriodPair, latticeEnd L = cmRing σ →
      WIdealAt σ L ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ from
    H 𝔞 (nonZeroDivisors.coe_ne_zero 𝔞) L hL
  intro I
  refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro x hx hI L hL
    have e : (⟨x, mem_nonZeroDivisors_of_ne_zero hI⟩ : (Ideal (𝓞 K))⁰) = spanNZ 1 one_ne_zero :=
      Subtype.ext (by show x = Ideal.span {1}; rw [Ideal.isUnit_iff.1 hx, Ideal.span_singleton_one])
    rw [e]
    exact wIdealAt_span σ L hL 1 one_ne_zero
  · intro a 𝔭 ha h𝔭 ih hI L hL
    have h𝔭0 : 𝔭 ≠ 0 := h𝔭.ne_zero
    let A : (Ideal (𝓞 K))⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩
    let P : (Ideal (𝓞 K))⁰ := ⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭0⟩
    have e : (⟨𝔭 * a, mem_nonZeroDivisors_of_ne_zero hI⟩ : (Ideal (𝓞 K))⁰) = A * P :=
      Subtype.ext (mul_comm 𝔭 a)
    obtain ⟨L', hL'lat, hL'⟩ :=
      exists_lattice_mul σ (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K) L hL (FractionalIdeal.mk0 K A)
    rw [e]
    exact wIdealAt_mul hC σ L hL A P L' hL'lat (ih ha L hL)
      (wIdealAt_prime hC hU σ L' hL' P (Ideal.isPrime_of_prime h𝔭))
end WIdeal
end GroundTheory.Heights₂.Heights.ChowlaSelberg
