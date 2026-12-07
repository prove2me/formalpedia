-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfTheta.ee_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:13.479912+00:00
-- url     : https://prove2.me/submissions/835c8189-d172-486d-b7d4-86b0c354cd38

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7b.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImPosScaledUpperHalfPlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfTheta
open Complex
open scoped Real
namespace GlobalTheory.CompanionTheory.HalfTheta
theorem _root_.solution (x : ℕ) (j : ℤ) (m : ℕ) (τ : ℂ) :
    ee ((((x : ℤ) + m * j : ℤ) : ℂ) ^ 2 * τ) =
      ee ((x : ℂ) ^ 2 * τ) * jacobiTheta₂_term j (2 * m * x * τ) (2 * m ^ 2 * τ) := by
  unfold ee jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.HalfTheta
