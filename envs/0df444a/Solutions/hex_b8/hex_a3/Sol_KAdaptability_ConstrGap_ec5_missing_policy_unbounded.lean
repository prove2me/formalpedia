-- Prove2me | solution 1 for KAdaptability.ConstrGap.ec5_missing_policy_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:30.235732+00:00
-- url     : https://prove2.me/submissions/5937e3e2-f294-49b2-98ab-84f9a9eda38c

import Mathlib
import Definitions.hex_b1.hex_7f.Def_KAdaptability_ConstrGap_Problem
import Definitions.hex_e1.hex_c4.Def_KAdaptability_ConstrGap_Values
import Definitions.hex_2a.hex_71.Def_KAdaptability_ConstrGap_Instance

open Matrix KAdaptability.ConstrGap

theorem solution (nQ K : ℕ) (x : Fin 0 → ℝ) (ys : Fin K → Fin nQ → ℝ)
    (hys : ∀ k, ys k ∈ (inst nQ).Y) (ystar : Fin nQ → ℝ) (hstar : ystar ∈ (inst nQ).Y)
    (hmiss : ∀ k, ys k ≠ ystar) :
    (inst nQ).objPK K x ys = ⊤ := by
  let ξ : Fin (nQ + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) ystar 1
  have hξ : ξ ∈ (inst nQ).Xi := by
    apply (ec4_Xi_iff nQ ξ).mpr
    refine ⟨fun q => ?_, by simp [ξ]⟩
    rcases (inst nQ).Y_binary ystar hstar q with h | h <;> simp [ξ, h]
  unfold Problem.objPK
  refine eq_top_iff.mpr (le_iSup_of_le ξ (le_iSup_of_le hξ ?_))
  simp only [inst, zero_mulVec, dotProduct_zero, EReal.coe_zero, zero_add]
  refine le_iInf fun k => le_iInf fun hk => ?_
  exfalso
  apply hmiss k
  funext q
  have hu := hk (Fin.castAdd nQ q)
  have hl := hk (Fin.natAdd nQ q)
  simp only [ec4W, ec4H, mulVec, dotProduct, of_apply, Fin.addCases_left,
    Fin.addCases_right] at hu hl
  simp [Fin.sum_univ_castSucc, ξ, (Fin.castSucc_ne_last q).symm] at hu hl
  rcases (inst nQ).Y_binary (ys k) (hys k) q with hy | hy <;>
    rcases (inst nQ).Y_binary ystar hstar q with hs | hs <;>
    linarith only [hy, hs, hu, hl]
