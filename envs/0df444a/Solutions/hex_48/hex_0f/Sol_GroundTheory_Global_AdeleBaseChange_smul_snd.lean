-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.smul_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:00.283777+00:00
-- url     : https://prove2.me/submissions/542f0c86-e0ec-4438-84a1-5ea3ce2091fb

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_41.hex_a3.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_snd_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
variable {K : Type*} [Field K] [NumberField K] [Algebra K M]
omit [NumberField K]
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (σ : M ≃ₐ[K] M) (x : 𝔸[M]) (w' : HeightOneSpectrum (𝓞 M)) :
    (σ • x).2 w' = finiteCompletionMap (σ : M ≃+* M) w' (x.2 (comapPrime (σ : M ≃+* M) w')) :=
  adeleRingEquiv_snd_eq _ x w'
end GroundTheory.Global.AdeleBaseChange
