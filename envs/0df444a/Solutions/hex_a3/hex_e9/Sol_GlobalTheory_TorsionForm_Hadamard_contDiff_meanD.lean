-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Hadamard.contDiff_meanD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:44.696703+00:00
-- url     : https://prove2.me/submissions/215c7ab0-62b6-41b8-b2c8-3522a4dc0e17

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
import Theorems.hex_e6.hex_6c.Thm_GlobalTheory_TorsionForm_Hadamard_contDiff_setIntegral_nat
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm MeasureTheory
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Hadamard
namespace GlobalTheory.TorsionForm.Hadamard
theorem _root_.solution {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : V → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (meanD f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hΨ : ContDiff ℝ ∞ (fun z : (V × V) × ℝ => fderiv ℝ f (z.1.1 + z.2 • z.1.2)) :=
    h1.comp (contDiff_fst.fst.add (contDiff_snd.smul contDiff_fst.snd))
  exact contDiff_infty.2 fun m =>
    contDiff_setIntegral_nat (volume : Measure ℝ) isCompact_Icc continuous_id m _ hΨ
end GlobalTheory.TorsionForm.Hadamard
