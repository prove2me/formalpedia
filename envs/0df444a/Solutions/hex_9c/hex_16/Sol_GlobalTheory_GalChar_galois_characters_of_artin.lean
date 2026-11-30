-- Prove2me | solution 1 for GlobalTheory.GalChar.galois_characters_of_artin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:59:48.598153+00:00
-- url     : https://prove2.me/submissions/f8fe5afa-197f-42df-b1ff-5be798d141dd

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_8f.hex_43.Thm_GlobalTheory_GalChar_hostHeckeFrame_twist_galois_characters
import Theorems.hex_10.hex_14.Thm_GlobalTheory_GalChar_hostHeckeFrame_toric_quotient_character
import Theorems.hex_de.hex_ee.Thm_GlobalTheory_GalChar_hostHeckeFrame_localisation_character_spec
import Theorems.hex_ae.hex_fa.Thm_GlobalTheory_GalChar_hostFrame_localisationTwistCharacterCompat
import Theorems.hex_80.hex_ec.Thm_GlobalTheory_GalChar_hostHeckeFrame_tame_galois_characters
import Theorems.hex_98.hex_20.Thm_GlobalTheory_GalChar_universal_anticyclotomic_character_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
namespace GlobalTheory.GalChar
theorem _root_.solution (R : Ranks) (H : Formalism.BasicNotions.Host R) (Ω : Type) [Field Ω] [Algebra H.E Ω]
    [IsAlgClosure H.E Ω] (cc : Ω ≃+* Ω) (hcc : IsCMConjOm H.E Ω cc) (e : Fin R.m → R.Psi → ℚ)
    (he : ∀ j τ, ∃ z : ℤ, e j τ = z) (C : GlobalTheory.Mem.Chr.HFrame H e)
    (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E) (art : Ideles H.E →* Gab H.E Ω)
    (ha : IsGlobalArtin art) :
    HeckeTwistCharactersDeltaChi H cc C art ∧ ToricHeckeQuotientCharacter H cc C art ∧ LocalisationCharacterSpec H cc C art ∧ LocalisationTwistCharacterCompat H C art ∧ TameInertiaGeneratorCharacterSpec H C art ∧
      ∀ l : ℕ, UniversalAnticyclotomicCharLaws H cc l :=
  ⟨hostHeckeFrame_twist_galois_characters C hcc ha he hg, hostHeckeFrame_toric_quotient_character C hcc ha he, hostHeckeFrame_localisation_character_spec C hcc ha he, hostFrame_localisationTwistCharacterCompat C ha, hostHeckeFrame_tame_galois_characters C ha he hg,
    fun l => universal_anticyclotomic_character_laws H cc l⟩
end GlobalTheory.GalChar
