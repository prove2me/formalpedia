-- Prove2me | solution 1 for GlobalTheory.T.eq_of_pieri_recursion_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:01:45.306525+00:00
-- url     : https://prove2.me/submissions/31428c8b-517e-47bb-9c21-d16d1b4eaa84

import Mathlib
import Definitions.hex_8a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PieriRecursionUnique
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PieriRecursionUniqueStatement
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_34.hex_b7.Thm_GlobalTheory_pieri_recursion_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (c : ℕ → ℂ) (V U : (Fin n → ℕ) → ℂ), (∀ l, ¬ Antitone l → V l = 0) → (∀ l, ¬ Antitone l → U l = 0) → (∀ l, Antitone l → ∀ j ≤ n, ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card = j), V (l + (fun i => if i ∈ J then 1 else 0)) = c j * V l) → (∀ l, Antitone l → ∀ j ≤ n, ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card = j), U (l + (fun i => if i ∈ J then 1 else 0)) = c j * U l) → V 0 = U 0 → V = U := by
  first | exact @GlobalTheory.pieri_recursion_unique | (intros; apply GlobalTheory.pieri_recursion_unique <;> all_goals assumption)
