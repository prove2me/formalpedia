-- Prove2me | solution 1 for GlobalTheory.SmLinSub.lie_smulR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:16.452923+00:00
-- url     : https://prove2.me/submissions/4c3b0b3a-5ac9-4da6-b1a4-cfac5022cbe3

import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_bc.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_DenseWeakVectors
import Definitions.hex_c8.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_Garding
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_43.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_ExpSup
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Set Metric
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.SmLinSub
open Formalism.MainNotions.S GlobalTheory.Ell
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SmLinSub
theorem _root_.solution (c : ℝ) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieOf G) : c • X ∈ lieOf G := by
  have h1 : Xᴴ * G + G * X = 0 := hX
  show (c • X)ᴴ * G + G * (c • X) = 0
  rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, ← smul_add, h1, smul_zero]
end GlobalTheory.SmLinSub
