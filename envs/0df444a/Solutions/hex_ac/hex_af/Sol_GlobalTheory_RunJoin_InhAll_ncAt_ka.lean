-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.ncAt_ka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:50:02.572694+00:00
-- url     : https://prove2.me/submissions/776e200a-20df-4ac2-9c2b-faef5a4cb4c4

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_28.hex_c0.Thm_GlobalTheory_RunJoin_InhAll_prog_last
import Theorems.hex_80.hex_9d.Thm_GlobalTheory_RunJoin_InhAll_sig_add
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {j : ℕ}
variable (X : RunN D) (j)
variable {j}
namespace GlobalTheory.RunJoin.InhAll
theorem _root_.solution (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau) : (X.kl : ℤ) + D.R.t + 1 ≤ ncAt (ka j X) τ := by
  have hp : 0 < (D.R.sigW j).1 := by
    have hk := Formalism.BasicNotions.Ranks.k_ge (R := D.R)
    show 0 < D.R.k + j - 1
    omega
  have hpq : (D.R.sigW j).1 + (D.R.sigW j).2 = D.R.r := sig_add h1 h2
  have hn : (ka j X).n = D.R.r + D.R.t := rfl
  have e : (ka j X).aP τ ⟨(D.R.sigW j).1 - 1, by omega⟩ = X.kl :=
    prog_last _ _ _ _ (by show ¬ ((D.R.sigW j).1 - 1 + 1 < (D.R.sigW j).1); omega)
  unfold ncAt
  rw [dif_pos hp]
  split_ifs <;> omega
end GlobalTheory.RunJoin.InhAll
