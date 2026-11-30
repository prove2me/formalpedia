-- Prove2me | solution 1 for P2M_GlobalTheory_FontaineFullyFaithful_exists_fixed_lift__d37297d641f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:41:20.207692+00:00
-- url     : https://prove2.me/submissions/723a6d74-0b25-45cc-85fa-c40cdbf9a5f9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
import Theorems.hex_e1.hex_92.Thm_GlobalTheory_FontaineFullyFaithful_exists_fixed_lift
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.FontaineFullyFaithful
namespace GlobalTheory.FontaineFullyFaithful
theorem _root_.solution {O R M N : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M]
    [Module O M] [AddCommGroup N] [Module O N] (ft : R ⊗[O] M →ₗ[R] R ⊗[O] N)
    (hinj : Function.Injective (fun n : N => (1 : R) ⊗ₜ[O] n))
    (hg : ∀ m : M, ∃ n, ft ((1 : R) ⊗ₜ[O] m) = (1 : R) ⊗ₜ[O] n) :
    ∃ F0 : M →ₗ[O] N, ∀ m, (1 : R) ⊗ₜ[O] F0 m = ft ((1 : R) ⊗ₜ[O] m) :=
  exists_fixed_lift ((ft.restrictScalars O).comp (TensorProduct.mk O R M 1)) hinj hg
end GlobalTheory.FontaineFullyFaithful
