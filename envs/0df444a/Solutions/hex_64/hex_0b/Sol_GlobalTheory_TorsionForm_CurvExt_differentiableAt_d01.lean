-- Prove2me | solution 1 for GlobalTheory.TorsionForm.CurvExt.differentiableAt_d01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:50.133645+00:00
-- url     : https://prove2.me/submissions/6536a490-94a6-4b95-8212-0e1182491051

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_ea.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecompositionStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibnizStatement
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction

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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.CurvExt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.CurvExt
theorem _root_.solution {φ : E → ℂ} {b : E} (hφ : ContDiffAt ℝ 2 φ b) (v : E) :
    DifferentiableAt ℝ (fun b' => d01 φ b' v) b := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) b :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold d01
  have h1 : DifferentiableAt ℝ (fun b' => fderiv ℝ φ b' v) b := hD.clm_apply (differentiableAt_const v)
  have h2 : DifferentiableAt ℝ (fun b' => fderiv ℝ φ b' (Complex.I • v)) b :=
    hD.clm_apply (differentiableAt_const _)
  exact (h1.add (h2.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
end GlobalTheory.TorsionForm.CurvExt
