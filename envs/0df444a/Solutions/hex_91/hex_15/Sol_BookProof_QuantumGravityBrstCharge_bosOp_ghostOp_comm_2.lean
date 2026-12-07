-- Prove2me | solution 2 for BookProof.QuantumGravityBrstCharge.bosOp_ghostOp_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:44.048148+00:00
-- url     : https://prove2.me/submissions/691bbf0f-1baf-47bc-b6b4-a4f4bb424357

-- Generated from ChapterQuantumGravityBrstCharge.lean — theorem BookProof.QuantumGravityBrstCharge.bosOp_ghostOp_comm
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Mathlib
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
open BookProof.QuantumGravityBrstCharge



open MvPolynomial BookProof.BRSTNilpotent BookProof.YangMillsHermite
open BookProof.QuantumGravity3DGauge

noncomputable section

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
variable {f : Fin n → Fin n → Fin n → ℝ} {G χ β : Fin n → R}
variable {d : ℕ}
variable {α : Type*}
theorem solution (S : Module.End ℂ qgPoly) (T : Module.End ℂ ghostSpace) :
    bosOp S * ghostOp T = ghostOp T * bosOp S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
