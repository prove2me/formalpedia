-- Prove2me | solution 1 for Formalism.L2.G.Pend.exists_coprime_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:19.12205+00:00
-- url     : https://prove2.me/submissions/a4cea3cc-0304-4749-8592-b130e8ef60c8

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G.Pend
theorem _root_.solution {y : kb p} (hy : y ≠ 0) : ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ y ^ m = 1 := by
  obtain ⟨q, hq, hyq⟩ := exists_pow_eq p y
  have h1 : y ^ (q - 1) = 1 := by
    have : y ^ (q - 1) * y = 1 * y := by rw [← pow_succ, Nat.sub_add_cancel hq.le, hyq, one_mul]
    exact mul_right_cancel₀ hy this
  obtain ⟨a, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q - 1) (by omega) p hp.out.ne_one
  refine ⟨m, Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _)),
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm).symm, ?_⟩
  rw [hn, mul_comm, pow_mul] at h1
  apply iterateFrobenius_inj (kb p) p a
  rw [iterateFrobenius_def, iterateFrobenius_def, h1, one_pow]
end Formalism.L2.G.Pend
