-- Prove2me | solution 1 for GlobalTheory.ThickenSaturated.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:56.067568+00:00
-- url     : https://prove2.me/submissions/4d917b21-96f1-4e6e-9984-953970fad4c5

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_a6.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsLeMemPowOfMulMemPowOfNonZeroDivisorStatement
import Definitions.hex_20.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ModuleFiniteQuotientMaximalPowStatement
import Definitions.hex_db.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsFiniteLocalLiftOfSaturatedIdeal
import Theorems.hex_44.hex_50.Thm_GlobalTheory_ThickenSaturated_isLocalRing_quot_pow
import Theorems.hex_d6.hex_ff.Thm_GlobalTheory_T_exists_le_mem_pow_of_mul_mem_pow_of_nonZeroDivisor
import Theorems.hex_af.hex_7a.Thm_GlobalTheory_T_module_finite_quotient_maximal_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.ThickenSaturated
namespace GlobalTheory.ThickenSaturated
theorem _root_.solution {K : Type} [Field K] {A : Type} [CommRing A] [IsNoetherianRing A] [Algebra K A]
    (δ : A) (hδ : ∀ a, δ * a = 0 → a = 0)
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra K B] [Module.Finite K B] (g : A →ₐ[K] B) :
    ∃ I : Ideal A, IsLocalRing (A ⧸ I) ∧ Module.Finite K (A ⧸ I) ∧ I ≤ RingHom.ker g ∧
      ∀ a, δ * a ∈ I → g a = 0 := by
  set mB := IsLocalRing.maximalIdeal B with hmB
  set m : Ideal A := mB.comap (g : A →+* B) with hm
  haveI : IsArtinianRing B := IsArtinianRing.of_finite K B
  obtain ⟨n, hn⟩ : IsNilpotent mB := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  have hj : m ^ (n + 1) ≤ RingHom.ker g := by
    intro x hx
    have h1 : x ∈ (mB ^ (n + 1)).comap (g : A →+* B) := Ideal.le_comap_pow _ _ hx
    rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot, Ideal.mem_comap, Ideal.mem_bot] at h1
    exact RingHom.mem_ker.2 h1
  obtain ⟨k, hjk, hk⟩ := GlobalTheory.T.exists_le_mem_pow_of_mul_mem_pow_of_nonZeroDivisor m δ hδ (n + 1)
  haveI : m.IsPrime := Ideal.comap_isPrime _ _
  have hinj : Function.Injective (Ideal.quotientMapₐ mB g le_rfl : A ⧸ m →ₐ[K] B ⧸ mB) :=
    Ideal.quotientMap_injective
  haveI : Module.Finite K (B ⧸ mB) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K mB).toLinearMap Ideal.Quotient.mk_surjective
  haveI hfin : Module.Finite K (A ⧸ m) := Module.Finite.of_injective (Ideal.quotientMapₐ mB g le_rfl : A ⧸ m →ₐ[K] B ⧸ mB).toLinearMap hinj
  haveI : IsArtinianRing (A ⧸ m) := IsArtinianRing.of_finite K (A ⧸ m)
  haveI : m.IsMaximal := Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  refine ⟨m ^ k, isLocalRing_quot_pow m k (by omega), GlobalTheory.T.module_finite_quotient_maximal_pow m hfin k,
    (Ideal.pow_le_pow_right hjk).trans hj, fun a ha => ?_⟩
  exact RingHom.mem_ker.1 (hj (hk a ha))
end GlobalTheory.ThickenSaturated
