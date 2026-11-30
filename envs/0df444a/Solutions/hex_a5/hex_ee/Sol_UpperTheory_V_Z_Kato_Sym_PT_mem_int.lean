-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.PT.mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:56.084238+00:00
-- url     : https://prove2.me/submissions/65bdf0c5-1a55-415a-ba6e-bae53ed87cc9

import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_IsIntegralOfMemOverY
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Definitions.hex_a5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_TopUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace UpperTheory.V.Z.Kato.Sym.PT
theorem _root_.solution (X : Tower Ω ε) (M : ℕ) (f : topL X M) (h : IsIntegral (Algebra.adjoin Ω {X.jK}) (f : X.K)) :
    letI := algPoly X (CongruenceSubgroup.Gamma M)
    f ∈ FunctionField.ringOfIntegers Ω (topL X M) := by
  letI := algPoly X (CongruenceSubgroup.Gamma M)
  obtain ⟨p, hpm, hp⟩ := h
  have hmem : ∀ P : Polynomial Ω, aeval X.jK P ∈ Algebra.adjoin Ω {X.jK} := fun P => by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨P, rfl⟩
  let g : Polynomial Ω →+* Algebra.adjoin Ω {X.jK} :=
    ((aeval X.jK).codRestrict (Algebra.adjoin Ω {X.jK}) hmem).toRingHom
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨P, rfl⟩ := hy
    exact ⟨P, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ :=
    lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts p).mpr fun n => hg _) hpm
  refine ⟨q, hqm, Subtype.val_injective ?_⟩
  have e1 : ((topL X M).subtype).comp (algebraMap (Polynomial Ω) (topL X M)) =
      (aeval X.jK : Polynomial Ω →ₐ[Ω] X.K).toRingHom := RingHom.ext fun P => coe_jPoly X _ P
  have e2 : (algebraMap (Algebra.adjoin Ω {X.jK}) X.K).comp g =
      (aeval X.jK : Polynomial Ω →ₐ[Ω] X.K).toRingHom := RingHom.ext fun P => rfl
  have key := Polynomial.hom_eval₂ q (algebraMap (Polynomial Ω) (topL X M)) (topL X M).subtype f
  rw [e1] at key
  rw [← hq, eval₂_map, e2] at hp
  show (topL X M).subtype (eval₂ (algebraMap (Polynomial Ω) (topL X M)) f q) = ((0 : topL X M) : X.K)
  rw [key, ZeroMemClass.coe_zero]
  exact hp
end UpperTheory.V.Z.Kato.Sym.PT
