-- Prove2me | solution 1 for GlobalTheory.TwRing.vals_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:21.236472+00:00
-- url     : https://prove2.me/submissions/ce9cdf57-cc50-4686-9abb-fddef825a648

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmConjugationOmega
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_65.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicUnramifiedCompletedIntegersStatement
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPadicAlgClPadicComplexEqComplexStatement
import Definitions.hex_43.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivAlgClosedOverNumberFieldCompEqStatement
import Definitions.hex_3d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOneStatement
import Definitions.hex_d3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOneStatement
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivFinExtIntegersPadicIntOfStatement
import Definitions.hex_ff.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersToCompletedUnramifiedCompositumStatement
import Definitions.hex_eb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePrimitiveRootStatement
import Definitions.hex_59.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiserStatement
import Definitions.hex_26.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaTildeIsUnitArgAtCmTypePlacesStatement
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAeStatement
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientFieldLowerBoundsStatement
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistRingsCharactersClassGroups
import Theorems.hex_07.hex_2e.Thm_GlobalTheory_Mem_UnrAe_unr_ae_and_level
import Theorems.hex_df.hex_e5.Thm_GlobalTheory_TwRing_hc_at
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
namespace GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
section General
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
  {O : Type} [CommRing O] [IsDomain O]
end General
end GlobalTheory.GalChar
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TwRing
open GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
theorem solution {E : Type} [Field E] [NumberField E] {K : Type} [Field K] (ε : K →+* ℂ) (χ : HChar E)
    (hv : χ.ValuesIn 0 ε) (χH : Formalism.L2.NC.HC E) (hH : χH.χ = (χ : Ideles E →* ℂˣ)) :
    ∀ᶠ v in Filter.cofinite, χH.At v (((χ.val v : ℂˣ) : ℂ) * (Real.sqrt (normV v) : ℂ) ^ (0 : ℤ)) ∧
      ∃ y : K, ε y = ((χ.val v : ℂˣ) : ℂ)⁻¹ := by
  filter_upwards [unr_ae χ] with v hu
  refine ⟨by simpa using (hc_at χ χH hH v).1 hu, ?_⟩
  obtain ⟨y, hy⟩ := hv v hu
  exact ⟨y⁻¹, by rw [map_inv₀, hy]; simp [HChar.valTw]⟩
