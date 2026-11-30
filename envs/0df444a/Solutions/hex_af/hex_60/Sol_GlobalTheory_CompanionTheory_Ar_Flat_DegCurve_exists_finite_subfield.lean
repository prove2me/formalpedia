-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.exists_finite_subfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:24.284136+00:00
-- url     : https://prove2.me/submissions/c72f7017-e5dc-46f3-b008-aa7806c18bb6

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution (K O : Type) [Field K] [CommRing O] [IsDomain O]
    [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] (p : ℕ) [Fact p.Prime] [CharP K p] (χ : O →+* K) :
    ∃ k : Subfield K, Finite k ∧ ∀ a, χ a ∈ k := by
  have hker : RingHom.ker χ ≠ ⊥ := by
    intro h
    have hp : (p : O) ∈ RingHom.ker χ := by
      rw [RingHom.mem_ker, map_natCast]; exact CharP.cast_eq_zero K p
    rw [h, Ideal.mem_bot] at hp
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hp)
  haveI : Finite (O ⧸ RingHom.ker χ) := Ideal.finiteQuotientOfFreeOfNeBot _ hker
  haveI : Finite χ.range := Finite.of_equiv _ (RingHom.quotientKerEquivRange χ).toEquiv
  have hinv : ∀ x ∈ χ.range, x⁻¹ ∈ χ.range := by
    intro x hx
    by_cases h0 : x = 0
    · simp [h0, zero_mem]
    have hinj : Function.Injective (fun y : χ.range => (⟨x, hx⟩ : χ.range) * y) := by
      intro y z h
      have : x * (y : K) = x * z := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ h0 this)
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj) 1
    have : x * (y : K) = 1 := congrArg Subtype.val hy
    rw [inv_eq_of_mul_eq_one_right this]
    exact y.2
  refine ⟨{ χ.range with inv_mem' := hinv }, ?_, fun a => ⟨a, rfl⟩⟩
  exact (inferInstance : Finite χ.range)
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
