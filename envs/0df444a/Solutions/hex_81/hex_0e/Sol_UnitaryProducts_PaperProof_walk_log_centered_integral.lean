-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_log_centered_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:36.996448+00:00
-- url     : https://prove2.me/submissions/6efadb82-a22b-4a6b-a922-9b69bf712961

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_4d.hex_18.Thm_UnitaryProducts_PaperProof_centered_integral
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H W : 𝕄}
    (hH : H.IsHermitian) (hn : ‖H‖ < π) (he : evol H 1 = W)
    (hcut : spectrum ℂ (evol H 1) ⊆ Complex.slitPlane) :
    H = I • (∫ u : ℝ in (0 : ℝ)..1, (W - 1) * walkLogResolvent W u) := by
  have hi := centered_integral hH hn hcut
  rw [he] at hi
  change H = I • walkLogIntegral W
  rw [hi, smul_smul, show I * (-I) = (1 : ℂ) by simp, one_smul]
end UnitaryProducts.PaperProof
