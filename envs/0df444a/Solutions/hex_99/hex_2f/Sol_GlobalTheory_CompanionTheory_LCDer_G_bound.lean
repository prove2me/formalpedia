-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.G_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:43.515719+00:00
-- url     : https://prove2.me/submissions/46d6db81-7421-4d11-91ad-20145d2ad1f7

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_a1.hex_3a.Thm_GlobalTheory_CompanionTheory_LCDer_wt_norm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution (k : ℕ) {Q : Sw} {M M' : complexMatrix3} {C : ℝ} {N : ℕ}
    (hC : ∀ M' ∈ nb M, ∀ (h : M22) (t : ℂ), (Matrix.of h).det ≠ 0 → t ≠ 0 → ‖J Q M' h t‖ ≤ C * jm N h t 1 1)
    (hM' : M' ∈ nb M) {p : M22 × ℂ} (hp : (Matrix.of p.1).det ≠ 0 ∧ p.2 ≠ 0) :
    ‖G k Q M' p‖ ≤ C * ((‖(Matrix.of p.1).det‖ ^ 2)⁻¹ * jm N p.1 p.2 1 1) := by
  have h1 := hC M' hM' p.1 p.2 hp.1 hp.2
  have h2 := wt_norm k p
  rw [G, norm_mul]
  calc ‖J Q M' p.1 p.2‖ * ‖wt k p‖ ≤ (C * jm N p.1 p.2 1 1) * (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = _ := by ring
end GlobalTheory.CompanionTheory.LCDer
