-- Prove2me | solution 1 for GlobalTheory.HeckeScalarSph.loc_mem_GLint_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:18:58.35262+00:00
-- url     : https://prove2.me/submissions/34c16494-a8c5-4350-a6b6-6fa4b51b17a3

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldAdeleSplitPlaceSupportIntegral
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_8a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSphericalStatement
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Theorems.hex_a6.hex_5b.Thm_GlobalTheory_HeckeScalarSph_mem_Umax_of_loc
import Theorems.hex_90.hex_4e.Thm_GlobalTheory_HeckeScalarSph_mem_GLint_iff
import Theorems.hex_6b.hex_b4.Thm_GlobalTheory_HeckeScalarSph_proj_mem
import Theorems.hex_9f.hex_73.Thm_Formalism_IndefR_Cx_proj_mem
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_7b.hex_57.Thm_GlobalTheory_SplitHeckeComm_mem_Umax_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeScalarSph
open GlobalTheory.SphLabelOps
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.HeckeScalarSph
theorem _root_.solution (s : SplitPlace L) {x : GAf L n} (hx : TrivOutside {s.v} x) :
    s.loc n x ∈ Formalism.UG.GLint (Fin n) (s.v.adicCompletionIntegers L⁺).toSubring ↔ x ∈ Umax L n := by
  rw [mem_GLint_iff, ← map_inv]
  exact ⟨fun h => mem_Umax_of_loc s x hx h.1 h.2,
    fun h => ⟨fun i j => proj_mem s (h i j), fun i j => proj_mem s (inv_mem h i j)⟩⟩
end GlobalTheory.HeckeScalarSph
