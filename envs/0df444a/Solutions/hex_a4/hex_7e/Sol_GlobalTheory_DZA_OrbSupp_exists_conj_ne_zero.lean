-- Prove2me | solution 1 for GlobalTheory.DZA.OrbSupp.exists_conj_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:47:03.300822+00:00
-- url     : https://prove2.me/submissions/c669372f-c891-4a54-8371-899a361b75a1

import Mathlib
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbIdEqZeroOfForall
import Theorems.hex_f3.hex_9c.Thm_GlobalTheory_DZA_OrbSupp_exists_twConj_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DZA GlobalTheory.DZA.OrbSupp
open GlobalTheory.BCT
variable {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.DZA.OrbSupp
theorem _root_.solution (K : Subgroup G) (γ : G) (f : G → ℂ) (h : twOrb (MonoidHom.id G) K γ f ≠ 0) :
    ∃ x, f (x⁻¹ * γ * x) ≠ 0 :=
  exists_twConj_ne_zero (MonoidHom.id G) K γ f h
end GlobalTheory.DZA.OrbSupp
