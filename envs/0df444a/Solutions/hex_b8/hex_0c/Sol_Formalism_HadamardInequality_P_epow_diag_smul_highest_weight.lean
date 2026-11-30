-- Prove2me | solution 1 for Formalism.HadamardInequality.P.epow_diag_smul_highest_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:46.53858+00:00
-- url     : https://prove2.me/submissions/7d7ff4b4-bf56-4867-b775-c9433e345eaa

import Mathlib
import Definitions.hex_6a.hex_19.Def_Formalism_GelfandTransference_Statement
import Definitions.hex_9c.hex_d8.Def_Formalism_GelfandTransference_GelfandCentral
import Definitions.hex_d8.hex_4a.Def_Formalism_GelfandTransference_HadamardGelfand_Gelfand
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
import Theorems.hex_3d.hex_9e.Thm_Formalism_HadamardInequality_P_epow_succ_right
import Theorems.hex_ae.hex_17.Thm_Formalism_HadamardInequality_P_epow_upper_kill
import Theorems.hex_b6.hex_ba.Thm_Formalism_HadamardInequality_P_comm_epow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.HadamardInequality Formalism.HadamardInequality.P
variable {A : Type} [Ring A] {n : ℕ}
variable {M : Type} [AddCommGroup M] [Module A M]
namespace Formalism.HadamardInequality.P
theorem _root_.solution (E : Fin n → Fin n → A) (hE : GlRel E) (ν : Fin n → ℤ) (v : M)
    (hv : ∀ a b : Fin n, a < b → E a b • v = 0) (hd : ∀ a : Fin n, E a a • v = ν a • v)
    (k : ℕ) (a : Fin n) :
    epow E (k + 1) a a • v =
      (ν a + (n : ℤ) - 1 - (a : ℤ)) • (epow E k a a • v) -
        ∑ b ∈ univ.filter (fun b : Fin n => a < b), epow E k b b • v := by
  set X : M := epow E k a a • v with hX
  have hterm : ∀ c : Fin n, epow E k a c • (E c a • v) =
      (if c = a then ν a • X else 0) +
        (if a < c then X - epow E k c c • v else 0) := by
    intro c
    rcases lt_trichotomy c a with hca | hca | hca
    · rw [hv c a hca, smul_zero, if_neg (ne_of_lt hca), if_neg (not_lt.mpr (le_of_lt hca)),
        add_zero]
    · subst hca
      rw [if_pos rfl, if_neg (lt_irrefl _), add_zero, hd, hX, smul_comm]
    · rw [if_neg (ne_of_gt hca), if_pos hca, zero_add]
      have hcomm := comm_epow E hE k a c c a
      simp only [if_true] at hcomm
      have h1 : epow E k a c * E c a = E c a * epow E k a c - epow E k c c + epow E k a a := by
        have h2 := congrArg (fun t => E c a * epow E k a c - t) hcomm
        simp only [sub_sub_cancel] at h2
        rw [h2]; abel
      rw [← mul_smul, h1, add_smul, sub_smul, mul_smul, epow_upper_kill E hE v hv k a c hca,
        smul_zero, zero_sub, hX]
      abel
  rw [epow_succ_right, Finset.sum_smul]
  simp_rw [mul_smul, hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ a, if_pos (Finset.mem_univ a),
    ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const]
  have hfil : univ.filter (fun b : Fin n => a < b) = Finset.Ioi a := by
    ext b; simp
  have hcard : (((Finset.Ioi a).card : ℕ) : ℤ) = (n : ℤ) - 1 - (a : ℤ) := by
    rw [Fin.card_Ioi]
    have := a.isLt
    omega
  rw [hfil, ← natCast_zsmul, hcard]
  simp only [sub_smul, add_smul]
  abel
end Formalism.HadamardInequality.P
