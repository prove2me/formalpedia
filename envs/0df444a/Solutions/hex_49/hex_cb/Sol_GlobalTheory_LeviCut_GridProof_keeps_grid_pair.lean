-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.keeps_grid_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:02.411082+00:00
-- url     : https://prove2.me/submissions/fbe38d75-c7bc-4819-8fc5-0541b816576a

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_20.hex_07.Thm_GlobalTheory_LeviCut_GridProof_keeps_mul
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_LeviCut_GridProof_grid_succ
import Theorems.hex_35.hex_5f.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {P : W → Prop} (g : ℕ → Module.End ℚ W) (k : ℕ) (hpair : Keeps P (g (k + 1) * g k)) :
    ∀ n, k + 2 ≤ n → (∀ m < n, m ≠ k → m ≠ k + 1 → Keeps P (g m)) →
      Keeps P ((List.range n).reverse.map g).prod := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn hm
    rw [grid_succ]
    by_cases hnk : n = k + 1
    · subst hnk
      rw [grid_succ, ← mul_assoc]
      exact keeps_mul hpair (keeps_grid g k fun m hm' => hm m (by omega) (by omega) (by omega))
    · exact keeps_mul (hm n (by omega) (by omega) hnk) (ih (by omega) fun m h1 h2 h3 => hm m (by omega) h2 h3)
end GlobalTheory.LeviCut.GridProof
