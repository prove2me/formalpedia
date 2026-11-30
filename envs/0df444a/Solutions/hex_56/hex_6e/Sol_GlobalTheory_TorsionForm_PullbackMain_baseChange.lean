-- Prove2me | solution 1 for GlobalTheory.TorsionForm.PullbackMain.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:31.841137+00:00
-- url     : https://prove2.me/submissions/c26cac9d-aade-4191-bb6e-ac2df7a0ecab

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiableStatement
import Definitions.hex_fd.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmoothStatement
import Definitions.hex_97.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmoothStatement
import Definitions.hex_45.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialPullbackDifferentiableStatement
import Definitions.hex_0b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplitStatement
import Definitions.hex_74.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymmStatement
import Definitions.hex_c5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceContDiff
import Theorems.hex_77.hex_70.Thm_GlobalTheory_TorsionForm_PullbackMain_slice_contDiff
import Theorems.hex_75.hex_73.Thm_GlobalTheory_TorsionForm_PullbackMain_curv_pullback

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
theorem _root_.solution : BaseChange := by
  intro E E' _ _ _ _ _ _ g n B τ M j h hD B' φ hB' hφ hmap β b hb T
  have key : ∀ u D K, IsHeatKernel (τ ∘ φ) M (fun l P => j l (φ P.1, P.2))
      (fun P => h (φ P.1, P.2)) β b u D K ↔
      IsHeatKernel τ M j h (fun i => fderiv ℂ φ b (β i)) (φ b) u D K := by
    intro u D K
    have hc : ∀ t, 0 < t → ∀ z' w z, ContDiffOn ℝ ∞
        (fun a : ℝ × (Fin g → ℂ) × (Fin g → ℂ) => K a.1 a.2.1 a.2.2) (Ioi 0 ×ˢ univ) →
        curv (τ ∘ φ) (fun P => h (φ P.1, P.2)) β b u (fun y => K t y z' w) z =
          curv τ h (fun i => fderiv ℂ φ b (β i)) (φ b) u (fun y => K t y z' w) z :=
      fun t ht z' w z hK => curv_pullback hD.1 hD.2.2.2.1 hD.2.2.2.2.1 hB' hφ hmap β hb u
        (slice_contDiff hK ht z' w) z
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, fun t ht z z' w => by rw [← hc t ht z' w z h1]; exact h3 t ht z z' w, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, fun t ht z z' w => by rw [hc t ht z' w z h1]; exact h3 t ht z z' w, h4⟩
  unfold IsTorsionForm IsHeatTrace
  simp only [key]
  exact Iff.rfl
end GlobalTheory.TorsionForm.PullbackMain
