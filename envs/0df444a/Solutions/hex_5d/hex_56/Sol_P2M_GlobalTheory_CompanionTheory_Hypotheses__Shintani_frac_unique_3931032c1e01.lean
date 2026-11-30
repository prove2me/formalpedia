-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_frac_unique_3931032c1e01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:34.481887+00:00
-- url     : https://prove2.me/submissions/6b57bb5b-fb1f-4952-b38d-ae34bf6def60

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution {s s' : ℚ} {m m' : ℕ} (h0 : 0 < s) (h1 : s ≤ 1) (h0' : 0 < s') (h1' : s' ≤ 1) (e : s + m = s' + m') : m = m' := by
  have a : (m : ℚ) < m' + 1 := by linarith
  have b : (m' : ℚ) < m + 1 := by linarith
  have a' : m < m' + 1 := by exact_mod_cast a
  have b' : m' < m + 1 := by exact_mod_cast b
  omega
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
