-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_ampleChart_le_d91de9c924f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:29:16.735639+00:00
-- url     : https://prove2.me/submissions/427ab562-851f-495c-8410-4b0579e979db

import Mathlib
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmplePowSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
import Theorems.hex_d5.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_mem_54d5c115769d
import Theorems.hex_8b.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_succ_dcafe66babb5
import Theorems.hex_a5.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_pow_sub_25f1e2a30df9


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
open MvPolynomial Pointwise
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
theorem _root_.solution {H : SubSystem S x Ω} {r j : ℕ} {h : Fin (r + 1) → Ω}
    (hH : ∀ l I, h l ∈ H.sub I) (w : Fin (j + 1) → Fin (r + 1)) (I : Chart x) :
    ampleChart H 1 (h (w 0)) I ⊆ ampleChart (H.pow (j + 1)) 1 (mono h w) I := by
  rintro a ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [SubSystem.pow_sub, one_mul] at hn
  rw [SubSystem.pow_sub, SubSystem.pow_sub, one_mul, ← pow_mul, mono_succ, mul_pow, ← mul_assoc,
    show (j + 1) * n = n + j * n by ring, pow_add, pow_mul]
  exact Submodule.mul_mem_mul hn (Submodule.pow_mem_pow _ (mono_mem hH _ I) n)
end GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
