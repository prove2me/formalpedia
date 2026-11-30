-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_redSys_pow_6339957ad07c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:09:59.756345+00:00
-- url     : https://prove2.me/submissions/a3ecfed9-5e67-4342-9af1-afa7266c6a5e

import Mathlib
import Definitions.hex_e3.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionLocal
import Definitions.hex_19.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionPowers
import Definitions.hex_85.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrictionSystems
import Theorems.hex_d8.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redGood_twist_a17ebf2d3318
import Theorems.hex_c3.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redSys_twist_fd6993fb0779
import Theorems.hex_ba.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redGood_twistSys_zero_86afa4105f62
import Theorems.hex_d9.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_redSys_twistSys_zero_4c3119d833e6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {K' : Type w} [Field K']
  [Algebra k K'] {N : ℕ} {x : Fin (N + 1) → Ω} {y : Fin (N + 1) → K'}
variable (hsp : primeOf (S := k) x ≤ primeOf (S := k) y) (hxy : ∀ i, y i ≠ 0 → x i ≠ 0)
include hsp
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {P : SubSystem k x Ω} {γ : Ω} (hP : RedGood hxy P γ) (n : ℕ) :
    RedGood hxy (P.pow n) (γ ^ n) ∧ redSys hxy (P.pow n) (γ ^ n) = (redSys hxy P γ).pow n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨redGood_twistSys_zero hsp hxy, redSys_twistSys_zero hsp hxy⟩
  | succ n ih =>
    rw [pow_succ]
    change RedGood hxy ((P.pow n).twist P) (γ ^ n * γ) ∧
      redSys hxy ((P.pow n).twist P) (γ ^ n * γ) = ((redSys hxy P γ).pow n).twist (redSys hxy P γ)
    exact ⟨redGood_twist hsp hxy ih.1 hP, by rw [redSys_twist hsp hxy ih.1 hP, ih.2]⟩
end GroundTheory.Heights₂.Heights.Kleiman
