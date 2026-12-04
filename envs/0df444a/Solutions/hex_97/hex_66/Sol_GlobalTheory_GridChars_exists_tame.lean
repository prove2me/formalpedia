-- Prove2me | solution 1 for GlobalTheory.GridChars.exists_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:01.519688+00:00
-- url     : https://prove2.me/submissions/00e695af-8e38-4fac-be88-be0f88f44f05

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
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d3.hex_11.Thm_Formalism_HC_Der_exists_lift
import Theorems.hex_1d.hex_46.Thm_GlobalTheory_Mem_Chr_AntiExist_exists_lift
import Theorems.hex_7b.hex_98.Thm_GlobalTheory_Mem_Chr_AntiExist_isUnitAt_of_residue
import Theorems.hex_ff.hex_b6.Thm_GlobalTheory_Mem_Chr_exists_tameLoc_of_residue
import Theorems.hex_60.hex_f0.Thm_GlobalTheory_Mem_Chr_exists_unit_of_root
import Theorems.hex_79.hex_e9.Thm_UpperTheory_Mu_exists_unit_of_root
import Theorems.hex_fc.hex_f8.Thm_UpperTheory_Mu_tame_ext_prime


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
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hw : Units.torsionOrder L + 1 < p) (hv : (p : 𝓞 L) ∈ v.asIdeal) (ε : Lˣ →* ℂˣ) :
    ∃ θ : (v.adicCompletion L)ˣ →* ℂˣ, TameLoc v θ ∧
      (∀ k : Lˣ, (∃ m : ℕ, 0 < m ∧ (k : L) ^ m = 1) → θ (atFin v k) = ε k) ∧
      ∃ k : Lˣ, IsUnitAt v (atFin v k) ∧ θ (atFin v k) ≠ 1 := by
  obtain ⟨θ0, hne, hext⟩ := UpperTheory.Mu.tame_ext_prime v hp hw hv (ε.comp (Units.map (algebraMap (𝓞 L) L).toMonoidHom))
  obtain ⟨b, hb⟩ : ∃ b, θ0 b ≠ 1 := by
    by_contra! hall
    exact hne (MonoidHom.ext hall)
  obtain ⟨θ, ht, hr, -⟩ := exists_tameLoc_of_residue L v θ0
  obtain ⟨k, y, hk, hy⟩ := exists_lift b
  refine ⟨θ, ht, fun z hz => ?_, k, isUnitAt_of_residue hk hy, by rwa [hr k y b hk hy]⟩
  obtain ⟨ζ, hζ⟩ := UpperTheory.Mu.exists_unit_of_root hz
  rw [hr z ζ (Units.map (Ideal.Quotient.mk v.asIdeal).toMonoidHom ζ) hζ.symm rfl, hext ζ (hζ ▸ hz)]
  exact congrArg ε (Units.ext hζ)
end GlobalTheory.GridChars
