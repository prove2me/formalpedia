-- Prove2me | solution 1 for GlobalTheory.GridChars.coprime_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:51:39.973924+00:00
-- url     : https://prove2.me/submissions/900ec20c-a63d-42a8-8149-3638d2e0e91f

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_54.hex_e7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_ResidueEisenstein
import Definitions.hex_8c.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WAddOneLtOfDvd
import Definitions.hex_27.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeOfMemChiGridBadPlaces
import Theorems.hex_e6.hex_83.Thm_GlobalTheory_GridChars_dvd_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GridChars
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.AntiExist GlobalTheory.ModelChar
variable {L : Type} [Field L] [NumberField L]
variable (v : HeightOneSpectrum (𝓞 L))
namespace GlobalTheory.GridChars
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 L) ∈ v.asIdeal) :
    (Nat.card (𝓞 L ⧸ v.asIdeal) - 1).Coprime p := by
  haveI : Finite (𝓞 L ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  refine ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hp.one_lt.ne' (Nat.dvd_one.1 ?_)).symm
  have h2 := Nat.dvd_sub (dvd_card v hp hv) h
  have : 0 < Nat.card (𝓞 L ⧸ v.asIdeal) := Nat.card_pos
  rwa [Nat.sub_sub_self this] at h2
end GlobalTheory.GridChars
