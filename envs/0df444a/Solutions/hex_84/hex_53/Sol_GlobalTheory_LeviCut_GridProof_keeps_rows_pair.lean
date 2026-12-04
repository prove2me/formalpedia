-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.keeps_rows_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:30.165563+00:00
-- url     : https://prove2.me/submissions/b5befbc2-69eb-4764-8c88-831d91bfa7dd

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_65.hex_a7.Thm_GlobalTheory_LeviCut_GridProof_keeps_one
import Theorems.hex_20.hex_07.Thm_GlobalTheory_LeviCut_GridProof_keeps_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {P : W → Prop} (A B : ℕ → Module.End ℚ W) :
    ∀ n s, (∀ j, s ≤ j → j < s + n → Keeps P (A j * B j)) →
      (∀ j j', s ≤ j → j < s + n → s ≤ j' → j' < s + n → j ≠ j' → Commute (A j') (B j)) →
      Keeps P (((List.range' s n).map A).prod * ((List.range' s n).map B).prod) := by
  intro n
  induction n with
  | zero => intro s _ _; simpa using keeps_one P
  | succ n ih =>
    intro s hp hc
    rw [List.range'_succ, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcomm : Commute ((List.range' (s + 1) n).map A).prod (B s) := by
      refine Commute.list_prod_left _ _ fun f hf => ?_
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hf
      rw [List.mem_range'_1] at hm'
      exact hc s m le_rfl (by omega) (by omega) (by omega) (by omega)
    have e : A s * ((List.range' (s + 1) n).map A).prod * (B s * ((List.range' (s + 1) n).map B).prod) =
        (A s * B s) * (((List.range' (s + 1) n).map A).prod * ((List.range' (s + 1) n).map B).prod) := by
      rw [mul_assoc, ← mul_assoc ((List.range' (s + 1) n).map A).prod, hcomm.eq]
      simp only [mul_assoc]
    rw [e]
    exact keeps_mul (hp s le_rfl (by omega))
      (ih (s + 1) (fun j h1 h2 => hp j (by omega) (by omega))
        fun j j' h1 h2 h3 h4 h5 => hc j j' (by omega) (by omega) (by omega) (by omega) h5)
end GlobalTheory.LeviCut.GridProof
