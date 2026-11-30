-- Prove2me | solution 1 for GlobalTheory.AbhyankarRootUnit.root_mem_maximalIdeal_and_mem_nonZeroDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:54:00.550312+00:00
-- url     : https://prove2.me/submissions/9a55cdf3-07c9-4e8a-85e9-bbd721d8ad02

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRootMemMaximalIdealNonZeroDivisors
import Theorems.hex_80.hex_08.Thm_GlobalTheory_AbhyankarRootUnit_root_not_isUnit
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_AbhyankarRootUnit_root_pow
import Theorems.hex_3e.hex_81.Thm_GlobalTheory_AbhyankarRootUnit_mem_maximalIdeal_and_mem_nonZeroDivisors_of_pow
import Theorems.hex_f7.hex_9a.Thm_GlobalTheory_AbhyankarLocal_toNorm_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbhyankarLocal.toNorm_coe



set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AbhyankarRootUnit
open scoped TensorProduct
namespace GlobalTheory.AbhyankarRootUnit
theorem _root_.solution : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D] (ψ : D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial S)), Irreducible π → 0 < e → ∀ [IsDomain D] [IsDiscreteValuationRing D] (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsMaximal], algebraMap D (Localization.AtPrime Q) (ψ.symm (AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C π : Polynomial S))) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q) ∧ algebraMap D (Localization.AtPrime Q) (ψ.symm (AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C π : Polynomial S))) ∈ nonZeroDivisors (Localization.AtPrime Q) := by
  intro S K L _ _ _ _ _ _ _ _ _ _ _ _ π e D _ _ ψ hπ he _ _ Q _
  have hπm : π ∈ maximalIdeal S := hπ.not_isUnit
  have hπL : algebraMap S L π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply S K L]
    intro h0
    rw [map_eq_zero_iff _ (algebraMap K L).injective,
      map_eq_zero_iff _ (IsFractionRing.injective S K)] at h0
    exact hπ.ne_zero h0
  refine mem_maximalIdeal_and_mem_nonZeroDivisors_of_pow S L π hπL e he D _ ?_ ?_ Q
  · rw [← map_pow, root_pow, AlgEquiv.commutes]
  · intro h
    exact root_not_isUnit S π hπm e he (by simpa using h.map ψ)
end GlobalTheory.AbhyankarRootUnit
