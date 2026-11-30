-- Prove2me | solution 1 for GlobalTheory.TorsionForm.PullbackMain.slice_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:39:34.333272+00:00
-- url     : https://prove2.me/submissions/8e2b73d9-9d5e-46c4-8604-1fb39d70db4e

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiableStatement
import Definitions.hex_fd.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmoothStatement
import Definitions.hex_97.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmoothStatement
import Definitions.hex_45.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialPullbackDifferentiableStatement
import Definitions.hex_0b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplitStatement
import Definitions.hex_74.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymmStatement
import Definitions.hex_c5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceContDiff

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.PullbackMain
namespace GlobalTheory.TorsionForm.PullbackMain
theorem _root_.solution {m g : ℕ} {K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext m →L[ℂ] Ext m}
    (hK : ContDiffOn ℝ ∞ (fun a : ℝ × (Fin g → ℂ) × (Fin g → ℂ) => K a.1 a.2.1 a.2.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (z' : Fin g → ℂ) (w : Ext m) : ContDiff ℝ ∞ (fun y => K t y z' w) := by
  have h1 : ContDiff ℝ ∞ (fun y : Fin g → ℂ => K t y z') :=
    hK.comp_contDiff (f := fun y : Fin g → ℂ => ((t, y, z') : ℝ × (Fin g → ℂ) × (Fin g → ℂ)))
      (by fun_prop) (fun y => ⟨ht, trivial⟩)
  exact ((ContinuousLinearMap.apply ℂ (Ext m) w).restrictScalars ℝ).contDiff.comp h1
end GlobalTheory.TorsionForm.PullbackMain
