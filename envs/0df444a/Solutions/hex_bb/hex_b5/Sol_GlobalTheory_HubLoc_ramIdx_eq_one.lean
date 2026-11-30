-- Prove2me | solution 1 for GlobalTheory.HubLoc.ramIdx_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:59.984862+00:00
-- url     : https://prove2.me/submissions/206e8a13-b182-4e0b-935c-9934806f8802

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_d5.hex_85.Thm_GlobalTheory_HubLoc_liesOver_of_mem
import Theorems.hex_92.hex_ec.Thm_Formalism_BasicNotions_liesOver_of_mem
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_1d.hex_5a.Thm_Formalism_HC_Der_inertia
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
namespace GlobalTheory.HubLoc
theorem _root_.solution {R : Ranks} (H : Host R) {l : ℕ} (hl : l.Prime) (hlN : ¬ l ∣ H.condN)
    (v : HeightOneSpectrum (𝓞 H.E)) (hv : v ∈ placesOver H.E l) :
    v.asIdeal.ramificationIdx ℤ = 1 := by
  have hgal := H.hostE_isGalois
  have : IsGaloisGroup Gal(H.E/ℚ) ℤ (𝓞 H.E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ H.E
  have := liesOver_of_mem hl hv
  have := v.isPrime
  have : Fact l.Prime := ⟨hl⟩
  have hp : (Ideal.span {(l : ℤ)}).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hl).irreducible).isPrime
  have hIn : Nat.card (v.asIdeal.inertia Gal(H.E/ℚ)) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨1, fun ⟨σ, hσ⟩ => Subtype.ext ?_⟩
    rw [AddSubgroup.mem_inertia] at hσ
    exact ((H.der.frob l hlN v.asIdeal).2.2.2 σ).mp hσ
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(l : ℤ)}) v.asIdeal Gal(H.E/ℚ),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(H.E/ℚ)) (Ideal.span {(l : ℤ)}) v.asIdeal, hIn]
end GlobalTheory.HubLoc
