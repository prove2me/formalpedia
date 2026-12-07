-- Prove2me | solution 1 for GlobalTheory.GoodSS.Heart.aeval_map_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:21.16798+00:00
-- url     : https://prove2.me/submissions/80c37420-0859-4c15-9eff-9ac1c29f1fed

import Mathlib
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_e7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSetStatement
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOperatorsRationalFormsCommuteStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentFormsIntermediateFieldStatement
import Definitions.hex_c7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexHeckeConjugatePlacePeterssonAdjointStatement
import Definitions.hex_85.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinpolySeparableOfComplexNormalReadingStatement
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorFormsIdempotentStatement
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKsFormOfAlgebraicFormsIsoStatement
import Definitions.hex_0f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalIntertwine
import Definitions.hex_37.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCommutationRealExpansion
import Theorems.hex_7e.hex_10.Thm_GlobalTheory_AevalIntertwine_aeval_intertwine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw Formalism.IndefR.NX
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GoodSS GlobalTheory.GoodSS.Heart
namespace GlobalTheory.GoodSS.Heart
theorem _root_.solution {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (A : Module.End K M) (B : Module.End K N) (h : ∀ x, f (A x) = B (f x)) (p : K[X]) (x : M) :
    f (Polynomial.aeval A p x) = Polynomial.aeval B p (f x) := by
  first
  | exact @_root_.GlobalTheory.AevalIntertwine.aeval_intertwine
  | exact _root_.GlobalTheory.AevalIntertwine.aeval_intertwine
  | (apply _root_.GlobalTheory.AevalIntertwine.aeval_intertwine <;> assumption)
  | (intros; apply _root_.GlobalTheory.AevalIntertwine.aeval_intertwine <;> assumption)
  | (intros; apply @_root_.GlobalTheory.AevalIntertwine.aeval_intertwine <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.AevalIntertwine.aeval_intertwine ..)
end GlobalTheory.GoodSS.Heart
