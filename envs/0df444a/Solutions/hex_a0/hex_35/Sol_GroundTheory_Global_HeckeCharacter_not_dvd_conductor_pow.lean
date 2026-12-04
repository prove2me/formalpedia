-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.not_dvd_conductor_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:28.892792+00:00
-- url     : https://prove2.me/submissions/55dd720d-bf89-42b7-a745-6efcd3c5d45d

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Theorems.hex_f8.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_pow_toIdele
import Theorems.hex_18.hex_76.Thm_GroundTheory_Global_HeckeCharacter_localComponent_apply
import Theorems.hex_04.hex_d1.Thm_GroundTheory_Global_HeckeCharacter_not_dvd_conductor_iff
import Theorems.hex_d8.hex_68.Thm_GroundTheory_Global_IdeleGroup_not_dvd_conductor_iff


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
    (n : ℕ) : ¬ v.asIdeal ∣ (χ ^ n).conductor := by
  rw [not_dvd_conductor_iff] at hv ⊢
  intro a ha
  have h : χ.localComponent v a = 1 := hv ha
  rw [MonoidHom.mem_ker]
  change (χ ^ n).localComponent v a = 1
  rw [localComponent_apply] at h ⊢
  rw [pow_toIdele, h, one_pow]
end GroundTheory.Global.HeckeCharacter
