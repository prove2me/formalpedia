-- Prove2me | solution 1 for GlobalTheory.HeckeScalarSph.finite_dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:47.983493+00:00
-- url     : https://prove2.me/submissions/0a36b998-8f95-4f7c-a1f4-ab9430c1807f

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
import Theorems.hex_d2.hex_08.Thm_GlobalTheory_HeckeScalarSph_exists_cong_conj
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_AlgFormsFin_exists_cover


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L⁺)) (a : GAf L n) :
    ((fun x : GAf L n => (x : GAf L n ⧸ Umax L n)) '' {x | ∃ k₁ ∈ locK n v, ∃ k₂ ∈ locK n v, x = k₁ * a * k₂}).Finite := by
  obtain ⟨N, hN, h⟩ := exists_cong_conj a
  obtain ⟨J, hJ⟩ := GlobalTheory.AlgFormsFin.exists_cover L n hN
  refine ((J.finite_toSet).image fun j : GAf L n => ((j * a : GAf L n) : GAf L n ⧸ Umax L n)).subset ?_
  rintro _ ⟨_, ⟨k₁, h₁, k₂, h₂, rfl⟩, rfl⟩
  obtain ⟨j, hj, κ, hκ, rfl⟩ := hJ k₁ h₁.1
  refine ⟨j, hj, QuotientGroup.eq.2 ?_⟩
  have := mul_mem (h κ hκ) h₂.1
  convert this using 1
  group
end GlobalTheory.HeckeScalarSph
