-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.coeff_asIdeal_eq_toIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:41:27.688191+00:00
-- url     : https://prove2.me/submissions/bc40b42c-44c0-4ebf-91c2-36b4ec14d669

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Theorems.hex_9e.hex_f4.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_of_not_dvd
import Theorems.hex_2e.hex_a8.Thm_GroundTheory_Global_HeckeCharacter_idealCharacter_primeIdealUnit
import Theorems.hex_18.hex_76.Thm_GroundTheory_Global_HeckeCharacter_localComponent_apply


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
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    χ.coeff v.asIdeal = χ.toIdele (finiteEmbedding v π) := by
  rw [χ.coeff_asIdeal_of_not_dvd hv, χ.idealCharacter_primeIdealUnit hv hπ, localComponent_apply]
end GroundTheory.Global.HeckeCharacter
