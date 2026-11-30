-- Prove2me | solution 1 for P2M_GlobalTheory_DualEval_liftAt_mk__snd_0b9e81a2aa16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:05:33.011361+00:00
-- url     : https://prove2.me/submissions/25211f89-8b02-4589-bf41-1534546ce3c1

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
import Theorems.hex_26.hex_26.Thm_GlobalTheory_DualEval_snd_of_mul_eq
import Theorems.hex_cd.hex_45.Thm_P2M_GlobalTheory_DualEval_liftAt_mk__mul_3cd3d6d4e09e
import Theorems.hex_fd.hex_f5.Thm_GlobalTheory_DualEval_psi_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.DualEval
attribute [local instance] RingHom.ker_isPrime
variable {S K : Type} [CommRing S] [Field K] (ψ : S →+* K)
namespace GlobalTheory.DualEval
theorem _root_.solution (φ : S →+* DualNumber K) (hφ : ∀ s, (φ s).fst = ψ s) (s : S)
    (t : (RingHom.ker ψ).primeCompl) :
    (liftAt ψ φ hφ (IsLocalization.mk' (Localization.AtPrime (RingHom.ker ψ)) s t)).snd =
      ((φ s).snd - ψ s / ψ t * (φ t).snd) / ψ t := by
  have := snd_of_mul_eq _ _ _ (by rw [hφ]; exact psi_ne_zero ψ t) (liftAt_mk'_mul ψ φ hφ s t)
  rw [hφ, hφ] at this
  exact this
end GlobalTheory.DualEval
