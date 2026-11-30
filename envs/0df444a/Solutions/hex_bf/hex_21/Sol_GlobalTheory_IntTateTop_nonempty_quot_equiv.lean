-- Prove2me | solution 1 for GlobalTheory.IntTateTop.nonempty_quot_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:44.193395+00:00
-- url     : https://prove2.me/submissions/74ecc8de-c51c-4532-8f88-bfff399f0746

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_26.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundary
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalTwoCocycleOfLocalTateDualityStatement
import Definitions.hex_3f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2Top
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
noncomputable section
open GlobalTheory GlobalTheory.IntTateTop
open GlobalTheory.TateTop Formalism.BasicNotions.Loc GlobalTheory.PadicH2Separated
namespace GlobalTheory.IntTateTop
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (N : Submodule R M)
    (z0 : M) (hinj : ∀ a : R, a • z0 ∈ N → a = 0) (hsurj : ∀ z : M, ∃ a : R, z - a • z0 ∈ N) :
    Nonempty ((M ⧸ N) ≃ₗ[R] R) := by
  let Φ : R →ₗ[R] M ⧸ N := N.mkQ.comp (LinearMap.toSpanSingleton R M z0)
  have h1 : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun a ha =>
    hinj a ((Submodule.Quotient.mk_eq_zero N).1 ha)
  have h2 : Function.Surjective Φ := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨a, ha⟩ := hsurj z
      exact ⟨a, ((Submodule.Quotient.eq N).2 ha).symm⟩
  exact ⟨(LinearEquiv.ofBijective Φ ⟨h1, h2⟩).symm⟩
end GlobalTheory.IntTateTop
