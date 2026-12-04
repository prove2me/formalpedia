-- Prove2me | solution 1 for GlobalTheory.GridChars.exists_prime_of_mem_chiGridBadPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:32:55.299481+00:00
-- url     : https://prove2.me/submissions/92ea7e8d-53ec-411c-b672-a846db1e80ee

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
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_ChiGrid_S1_mem_OmF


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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Formalism.L2.Host GlobalTheory.Mem.Chr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridChars
theorem _root_.solution {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ S1 D) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 D.host.F) ∈ v.asIdeal := by
  rcases (S1_mem_OmF D).1 hv with h | h | h | h
  exacts [⟨_, D.host.g_prime 0, h⟩, ⟨_, D.host.g_prime 1, h⟩, ⟨_, D.host.pde_prime, h⟩, ⟨_, D.host.pde'_prime, h⟩]
end GlobalTheory.GridChars
