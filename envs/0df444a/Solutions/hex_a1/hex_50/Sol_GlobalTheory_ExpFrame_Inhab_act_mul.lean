-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Inhab.act_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:56:32.210116+00:00
-- url     : https://prove2.me/submissions/0826b4e9-6f7f-41e7-86f7-b245a39210d9

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOkEig
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_ExpFrame_GLInhab_grp_oneVec
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_ExpFrame_GLInhab_oneVec_ne_zero
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open NumberField IsDedekindDomain TensorProduct
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.L2.DIV Formalism.ConjugateSelfDual Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory.ExpFrame.GLInhab (oneVec oneVec_ne_zero grp_oneVec one_mem_dualWeyl)
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Inhab
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.ExpFrame.Inhab
theorem _root_.solution (N : ℕ) (mu : Unit → ℕ → ℕ) (g h : GL (Fin N) ℤ_[l]) : act l N mu (g * h) = act l N mu g * act l N mu h := by
  have e : (fun _ : Unit => Matrix.GeneralLinearGroup.map (n := Fin N) (embZ l) (g * h)) =
    (fun _ : Unit => Matrix.GeneralLinearGroup.map (n := Fin N) (embZ l) g) * fun _ => Matrix.GeneralLinearGroup.map (embZ l) h :=
      funext fun _ => map_mul _ _ _
  have e2 : ∀ a b, grp (PadicAlgCl l) N mu (a * b) = grp (PadicAlgCl l) N mu a * grp (PadicAlgCl l) N mu b := fun a b => map_mul _ _ _
  rw [act, e, e2, map_mul, Units.val_mul, map_mul, act, act, smul_mul_smul_comm]
end GlobalTheory.ExpFrame.Inhab
