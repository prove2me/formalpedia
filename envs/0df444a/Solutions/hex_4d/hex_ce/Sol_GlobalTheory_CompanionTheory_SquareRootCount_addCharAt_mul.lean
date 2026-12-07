-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareRootCount.addCharAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:48.169809+00:00
-- url     : https://prove2.me/submissions/853d2406-00a2-4a20-98a6-a99ab2371654

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount
namespace GlobalTheory.CompanionTheory.SquareRootCount
theorem _root_.solution {g e : ℕ} (hg : 0 < g) (he : 0 < e) (t : ℤ) :
    addCharAt (g * e) ((g : ℤ) * t) = addCharAt e t := by
  unfold addCharAt
  congr 1
  have h1 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
end GlobalTheory.CompanionTheory.SquareRootCount
