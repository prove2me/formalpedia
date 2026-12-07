-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeSq.norm_char_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:21.856158+00:00
-- url     : https://prove2.me/submissions/9cd19fcd-6eb4-4d9c-a0f3-35ec84fb505a

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSquareCoefficientLeDivisorBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeSq
namespace GlobalTheory.CompanionTheory.HeckeSq
theorem _root_.solution {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ‖χ (p : ZMod N)‖ = 1 := by
  haveI : NeZero N := ⟨by rintro rfl; exact hpN (dvd_zero p)⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  rw [← hu]
  exact DirichletCharacter.unit_norm_eq_one χ u
end GlobalTheory.CompanionTheory.HeckeSq
