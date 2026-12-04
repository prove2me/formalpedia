-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_h1SUnitsToSPic_eq_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:26:37.988235+00:00
-- url     : https://prove2.me/submissions/b9bb0017-50a4-4e5f-a44a-99e72da0bb41

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_ProfCoh_exists_h1SUnitsToSPic_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsSepClosed Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (hn : n ≠ 0)
    (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal) (c : sPic S) (k : ℕ) (hc : n ^ k • c = 0) :
    ∃ h, h1SUnitsToSPic (Ω := Ω) S h = c := by
  refine exists_h1SUnitsToSPic_eq S (pow_ne_zero k hn) (fun v hv h => hnS v hv ?_) c hc
  rw [Nat.cast_pow] at h
  exact v.isPrime.mem_of_pow_mem k h
end GroundTheory.ProfCoh
