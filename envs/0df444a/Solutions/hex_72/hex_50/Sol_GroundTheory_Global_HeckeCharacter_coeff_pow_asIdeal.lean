-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.coeff_pow_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:31.711256+00:00
-- url     : https://prove2.me/submissions/4398801a-7467-4446-ae90-ea1267c3046e

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Theorems.hex_f8.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_pow_toIdele
import Theorems.hex_8c.hex_8b.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_eq_toIdele
import Theorems.hex_a0.hex_35.Thm_GroundTheory_Global_HeckeCharacter_not_dvd_conductor_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ χ.conductor)
    (n : ℕ) : (χ ^ n).coeff v.asIdeal = χ.coeff v.asIdeal ^ n := by
  obtain ⟨π, hπ⟩ := exists_uniformizer v
  rw [(χ ^ n).coeff_asIdeal_eq_toIdele (χ.not_dvd_conductor_pow hv n) hπ,
    χ.coeff_asIdeal_eq_toIdele hv hπ, pow_toIdele, Circle.coe_pow]
end GroundTheory.Global.HeckeCharacter
