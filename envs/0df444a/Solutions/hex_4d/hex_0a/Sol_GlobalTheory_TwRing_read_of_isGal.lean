-- Prove2me | solution 1 for GlobalTheory.TwRing.read_of_isGal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:56:31.536573+00:00
-- url     : https://prove2.me/submissions/9ba827fd-b62a-461c-9d2a-91a73e4fac1f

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
import Theorems.hex_17.hex_e5.Thm_Formalism_L2_NC_normV_ne_zero
import Theorems.hex_97.hex_87.Thm_GlobalTheory_GalChar_away_ae
import Theorems.hex_07.hex_2e.Thm_GlobalTheory_Mem_UnrAe_unr_ae_and_level
import Theorems.hex_49.hex_66.Thm_GlobalTheory_TwRing_frob_read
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
theorem solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
    {O : Type} [CommRing O] [IsDomain O] [TopologicalSpace O] {art : Ideles E →* Gab E Ω} (ha : IsGlobalArtin art)
    {κ : FractionRing O →+* Qbar l} {ι : Qbar l ≃+* ℂ} {χ : HChar E} {n : (E →+* ℂ) → ℤ} {r : G E Ω →* Oˣ}
    (h : IsGal art κ ι χ n r) (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω) (hpl : ∀ P, IsPlaceOver (pl P) P)
    {L : Type} [Field L] (eL : L →+* FractionRing O) (embC : L →+* ℂ) (hL : ∀ x, ι (κ (eL x)) = embC x)
    (χH : Formalism.L2.NC.HC E) (w : ℤ)
    (hχ : ∀ᶠ v in Filter.cofinite, χH.At v (((χ.val v : ℂˣ) : ℂ) * (Real.sqrt (normV v) : ℂ) ^ w) ∧
      ∃ y : L, embC y = ((χ.val v : ℂˣ) : ℂ)⁻¹) :
    Formalism.L2.NC.Read pl r (algebraMap O (FractionRing O)) eL embC χH w := by
  have hall := hχ.and ((unr_ae χ).and (away_ae (E := E) l (Fact.out : l.Prime).ne_zero))
  refine ⟨(Filter.eventually_cofinite.1 hall).toFinset, fun P hP => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
  obtain ⟨⟨hAt, y, hy⟩, hu, hl⟩ := hP
  refine ⟨_, hAt, y, ?_, fun σ hσ => frob_read ha h eL embC hL (Or.inl hl) hu (hpl P) hσ hy⟩
  have h0 : (Real.sqrt (normV P) : ℂ) ≠ 0 := by
    have := Formalism.L2.NC.normV_ne_zero P
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero this)).ne'
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ h0), mul_one, hy]
