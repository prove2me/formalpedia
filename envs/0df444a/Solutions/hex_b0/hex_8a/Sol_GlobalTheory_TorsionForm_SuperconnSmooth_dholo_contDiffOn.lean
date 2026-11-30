-- Prove2me | solution 1 for GlobalTheory.TorsionForm.SuperconnSmooth.dholo_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:17.557552+00:00
-- url     : https://prove2.me/submissions/2d404549-9df6-44e9-ba4e-13e5d652a55d

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnSmooth
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {U : Set V}
namespace GlobalTheory.TorsionForm.SuperconnSmooth
theorem _root_.solution (hU : IsOpen U) {f : V → W} (hf : ContDiffOn ℝ ∞ f U) {v : V → V}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun P => d10 f P (v P)) U := by
  have hdf : ContDiffOn ℝ ∞ (fun P => fderiv ℝ f P) U := hf.fderiv_of_isOpen (m := ∞) hU (by simp)
  unfold d10
  exact (contDiffOn_const (c := (1 / 2 : ℂ))).smul ((hdf.clm_apply hv).sub
    ((contDiffOn_const (c := Complex.I)).smul
      (hdf.clm_apply ((contDiffOn_const (c := Complex.I)).smul hv))))
end GlobalTheory.TorsionForm.SuperconnSmooth
