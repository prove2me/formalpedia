-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.root_of_unity_character_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:51.211916+00:00
-- url     : https://prove2.me/submissions/6cf86966-ef8c-42b2-b8c9-28dcac34dbdb

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
import Theorems.hex_97.hex_8a.Thm_GlobalTheory_CompanionTheory_HalfWeight_ee_intCast
import Theorems.hex_3c.hex_38.Thm_GlobalTheory_CompanionTheory_HalfWeight_root_of_unity_character_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (d : ℕ) (hd : 0 < d) (m k : ℤ) : e1 d (m + d * k) = e1 d m := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [root_of_unity_character_add]
  have : e1 d (d * k) = 1 := by
    unfold e1
    have : (((d : ℤ) * k : ℤ) : ℂ) / d = (k : ℂ) := by
      push_cast
      field_simp
    rw [this, ee_intCast]
  rw [this, mul_one]
end GlobalTheory.CompanionTheory.HalfWeight
