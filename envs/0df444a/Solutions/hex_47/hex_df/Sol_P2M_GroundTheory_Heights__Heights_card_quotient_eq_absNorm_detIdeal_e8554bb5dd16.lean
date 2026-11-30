-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_card_quotient_eq_absNorm_detIdeal_e8554bb5dd16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:26.678592+00:00
-- url     : https://prove2.me/submissions/55a5e7c4-b7d2-45c4-922f-5c39030b00b5

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
import Theorems.hex_4a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_card_quotient_succ_d2869e8a72dd
import Theorems.hex_08.hex_80.Thm_P2M_GroundTheory_Heights__Heights_detIdeal_succ_a585f03059f7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution :
    ∀ (r : ℕ) (E : Submodule (𝓞 K) (Fin r → 𝓞 K)),
      Nat.card ((Fin r → 𝓞 K) ⧸ E) = Ideal.absNorm (detIdeal E)
  | 0, E => by
    have hE : E = ⊤ := Subsingleton.elim _ _
    have hd : detIdeal E = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have := det_mem_detIdeal E (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      rwa [det_isEmpty] at this
    rw [hd, Ideal.absNorm_top, hE]
    exact Nat.card_unique
  | r + 1, E => by
    rw [card_quotient_succ, solution r, detIdeal_succ, map_mul,
      Ideal.absNorm_apply (E.map (LinearMap.proj 0)), Submodule.cardQuot_apply, mul_comm]
end GroundTheory.Heights₂.Heights
