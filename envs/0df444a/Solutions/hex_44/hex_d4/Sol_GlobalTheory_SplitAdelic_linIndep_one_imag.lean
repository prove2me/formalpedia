-- Prove2me | solution 1 for GlobalTheory.SplitAdelic.linIndep_one_imag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:04.41664+00:00
-- url     : https://prove2.me/submissions/efa2008b-5953-40fe-9740-e033adc16485

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.SplitAdelic
open TensorProduct GlobalTheory.InertUmax GlobalTheory.SplitLift
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitAdelic
theorem _root_.solution (δ : L) (hδ : IsCMField.complexConj L δ = -δ) (hδ0 : δ ≠ 0) :
    LinearIndependent L⁺ ![(1 : L), δ] := by
  rw [LinearIndependent.pair_iff]
  intro a t h
  rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
  have h2 := congrArg (IsCMField.complexConj L) h
  rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hδ, map_zero] at h2
  have ht : algebraMap L⁺ L t * δ = 0 := by linear_combination (h - h2) / 2
  have ht' : algebraMap L⁺ L t = 0 := (mul_eq_zero.mp ht).resolve_right hδ0
  have hs : algebraMap L⁺ L a = 0 := by linear_combination (h + h2) / 2
  exact ⟨(algebraMap L⁺ L).injective (hs.trans (map_zero _).symm),
    (algebraMap L⁺ L).injective (ht'.trans (map_zero _).symm)⟩
end GlobalTheory.SplitAdelic
