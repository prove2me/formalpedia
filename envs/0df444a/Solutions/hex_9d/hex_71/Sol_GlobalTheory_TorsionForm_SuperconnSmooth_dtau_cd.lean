-- Prove2me | solution 1 for GlobalTheory.TorsionForm.SuperconnSmooth.dtau_cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:24:03.681214+00:00
-- url     : https://prove2.me/submissions/1e7ed232-4378-439e-a5db-a5ed31d5a772

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Theorems.hex_94.hex_a0.Thm_GlobalTheory_FlatSmooth_analyticOnNhd_of_differentiableOn
import Theorems.hex_4f.hex_1e.Thm_GlobalTheory_ThetaMetSmooth_analyticOnNhd_of_differentiableOn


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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionForm.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (i j : Fin g) (v : E) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => fderiv ℂ (fun b => τ b i j) P.1 v) (cov B g) := by
  have h1 : ContDiffOn ℂ ∞ (fun b => τ b i j) B :=
    (GlobalTheory.ThetaMetSmooth.analyticOnNhd_of_differentiableOn hτ.1 (hτ.2.1 i j)).contDiffOn
      hτ.1.uniqueDiffOn
  have h2 : ContDiffOn ℂ ∞ (fun b => fderiv ℂ (fun b => τ b i j) b v) B :=
    (h1.fderiv_of_isOpen (m := ∞) hτ.1 (by simp)).clm_apply contDiffOn_const
  exact (h2.restrict_scalars ℝ).comp contDiff_fst.contDiffOn fun P hP => hP.1
end GlobalTheory.TorsionForm.SuperconnSmooth
