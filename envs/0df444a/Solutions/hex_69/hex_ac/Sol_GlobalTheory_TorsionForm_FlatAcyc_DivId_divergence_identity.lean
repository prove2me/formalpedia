-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DivId.divergence_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:42:09.739121+00:00
-- url     : https://prove2.me/submissions/e1ea37ae-7c7d-4201-a76d-9f50c3cca0bc

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Theorems.hex_f6.hex_a5.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_d10_sum_scalar
import Theorems.hex_50.hex_a0.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_d10_const_mul
import Theorems.hex_51.hex_f9.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_d10_ofReal_eq_mul_log
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_differentiableAt_d01
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_53.hex_b8.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_conj_eq_conj_dbar
import Theorems.hex_38.hex_49.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_mul_leibniz
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DivId
namespace GlobalTheory.TorsionForm.FlatAcyc.DivId
theorem _root_.solution : ∀ {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (H : (Fin g → ℂ) → ℝ), ContDiff ℝ ∞ H → (∀ z, 0 < H z) → ∀ (u : (Fin g → ℂ) → ℂ), ContDiff ℝ ∞ u → ∀ z : Fin g → ℂ, ∑ a, d10 (fun z' => (H z' : ℂ) * starRingEnd ℂ (u z') * ∑ c, G a c * d01 u z' (ev c)) z (ev a) = (H z : ℂ) * starRingEnd ℂ (u z) * (∑ a, ∑ c, G a c * (d10 (fun z' => d01 u z' (ev c)) z (ev a) + d10 (fun z' => (Real.log (H z') : ℂ)) z (ev a) * d01 u z (ev c))) + (H z : ℂ) * ∑ a, ∑ c, G a c * (starRingEnd ℂ (d01 u z (ev a)) * d01 u z (ev c)) := by
  intro g G H hH hpos u hu z
  have hHd : DifferentiableAt ℝ H z := (hH.differentiable (by simp)) z
  have hud : DifferentiableAt ℝ u z := (hu.differentiable (by simp)) z
  have hHc : DifferentiableAt ℝ (fun z' => (H z' : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hHd
  have huc : DifferentiableAt ℝ (fun z' => starRingEnd ℂ (u z')) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z hud
  have hterm : ∀ a c, DifferentiableAt ℝ (fun z' => G a c * d01 u z' (ev c)) z := fun a c =>
    (differentiableAt_d01 hu _ z).const_mul _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : DifferentiableAt ℝ (fun z' => ∑ c, G a c * d01 u z' (ev c)) z :=
    DifferentiableAt.fun_sum fun c _ => hterm a c
  rw [dz_mul_leibniz (φ := fun z' => (H z' : ℂ) * starRingEnd ℂ (u z')) (hHc.mul huc) hs,
    dz_mul_leibniz hHc huc, dz_conj_eq_conj_dbar hud, d10_ofReal_eq_mul_log hHd (hpos z).ne',
    d10_sum_scalar _ (fun c _ => hterm a c)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [d10_const_mul _ (differentiableAt_d01 hu _ z)]
  ring
end GlobalTheory.TorsionForm.FlatAcyc.DivId
