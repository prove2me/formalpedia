-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.nb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:19:20.722297+00:00
-- url     : https://prove2.me/submissions/20b5a0cf-d293-44a3-90ea-55e347c47ed3

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution {M : complexMatrix3} (hM : (Matrix.of M).det ≠ 0) : nb M ∈ 𝓝 M := by
  have hdet : Continuous (fun M' : complexMatrix3 => (Matrix.of M').det) :=
    Continuous.matrix_det (by exact continuous_id)
  have hinv : ContinuousAt minv M := by
    have := continuousAt_matrix_inv (Matrix.of M) (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hM)
    exact this
  have h1 : ∀ᶠ M' in 𝓝 M, (Matrix.of M').det ≠ 0 := hdet.continuousAt.eventually_ne hM
  have h2 : ∀ᶠ M' in 𝓝 M, ‖minv M'‖ < ‖minv M‖ + 1 :=
    (continuous_norm.continuousAt.comp hinv).eventually (gt_mem_nhds (lt_add_one _))
  have h3 : ∀ᶠ M' in 𝓝 M, ‖M'‖ < ‖M‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h1, h2, h3] with M' a b c using ⟨a, b, c⟩
end GlobalTheory.CompanionTheory.LCDer
