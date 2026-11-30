-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_cons_eq_snoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:37.837873+00:00
-- url     : https://prove2.me/submissions/a46552b1-28cd-4cde-85d7-b9e25d2ed87c

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_82.hex_38.Thm_GroundTheory_Automorphic_Sobolev_contDiff_dT
import Theorems.hex_e4.hex_f1.Thm_GroundTheory_Automorphic_Sobolev_dT_cons
import Theorems.hex_ea.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_fderiv_fderiv_apply_comm
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {k : ℕ} (a : 𝔼) (w : Fin k → 𝔼) :
    ∀ {f : 𝔼 → ℂ}, ContDiff ℝ ∞ f → dT (Fin.cons a w) f = dT (Fin.snoc w a) f := by
  induction k with
  | zero =>
    intro f _
    have : (Fin.cons a w : Fin 1 → 𝔼) = Fin.snoc w a := by
      funext i
      fin_cases i
      rfl
    rw [this]
  | succ k ih =>
    intro f hf
    rw [← Fin.cons_self_tail w]
    set b := w 0
    set w' := Fin.tail w
    have h1 : dT (Fin.cons a (Fin.cons b w')) f =
        fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (dT w' f) y a) x b := by
      rw [dT_cons hf, dT_cons hf]
      funext x
      exact fderiv_fderiv_apply_comm (contDiff_dT hf w') x a b
    have h2 : (fun y ↦ fderiv ℝ (dT w' f) y a) = dT (Fin.snoc w' a) f := by
      rw [← ih w' hf, dT_cons hf]
    calc dT (Fin.cons a (Fin.cons b w')) f
        = fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (dT w' f) y a) x b := h1
      _ = fun x ↦ fderiv ℝ (dT (Fin.snoc w' a) f) x b := by rw [h2]
      _ = dT (Fin.cons b (Fin.snoc w' a)) f := (dT_cons hf _ _).symm
      _ = dT (Fin.snoc (Fin.cons b w') a) f := by rw [Fin.cons_snoc_eq_snoc_cons]
end GroundTheory.Automorphic.Sobolev
