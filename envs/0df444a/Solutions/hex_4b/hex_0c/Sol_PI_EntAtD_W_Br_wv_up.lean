-- Prove2me | solution 1 for PI.EntAtD.W.Br.wv_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:43:34.665133+00:00
-- url     : https://prove2.me/submissions/e9ced260-a34c-4059-b705-5c7c3e3c576c

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
import Theorems.hex_6d.hex_66.Thm_PI_EntAtD_W_Br_up_apply_true
import Theorems.hex_3b.hex_6a.Thm_PI_EntAtD_W_Br_tsub_up
import Theorems.hex_c2.hex_32.Thm_PI_EntAtD_W_Br_fact_up
import Theorems.hex_11.hex_96.Thm_PI_EntAtD_W_Br_binom_up
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace PI.EntAtD.W
open PI.EntAtD
namespace Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
private theorem up_zT (κ : ZV H N0 N1 →₀ ℕ) (t : H) (a : Fin N0) (b : Fin N1) :
    up κ t a b (zT t a b) = κ (zT t a b) + 1 := by
  rw [up_apply_true, if_pos rfl]
private theorem alg_lemma_8 (p q B B0 P' F T : ℕ) (hB : p * q * B = B0 * F * T) (hFT : F = T) :
    p * q * (B * P') = B0 * (T * P') * T := by
  subst hFT
  calc p * q * (B * P') = (p * q * B) * P' := by ring
    _ = _ := by rw [hB]; ring
variable [DecidableEq H]
end Br
end PI.EntAtD.W
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
namespace PI.EntAtD.W.Br
theorem _root_.solution {c κ : ZV H N0 N1 →₀ ℕ} {t : H} {a : Fin N0} {b : Fin N1} (hle : up κ t a b ≤ c)
    (hFG : (c - κ) (zF t a b) = (c - κ) (zT t a b)) :
    (κ (zT t a b) + 1) * (κ (zF t a b) + 1) * wv c (up κ t a b) = wv c κ * (c - κ) (zT t a b) := by
  have hB := binom_up hle
  have hP := fact_up (c - up κ t a b) t a b
  rw [← tsub_up hle] at hP
  have hv : (c - up κ t a b) (zT t a b) + 1 = (c - κ) (zT t a b) := by
    rw [tsub_up hle, up_zT]
  unfold wv
  rw [hP, hv]
  exact alg_lemma_8 _ _ _ _ _ _ _ hB hFG
end PI.EntAtD.W.Br
