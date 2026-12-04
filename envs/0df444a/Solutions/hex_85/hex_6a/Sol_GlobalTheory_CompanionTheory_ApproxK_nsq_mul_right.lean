-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ApproxK.nsq_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:58:08.330487+00:00
-- url     : https://prove2.me/submissions/f75cf432-b7c1-4036-90a6-fc110651dd5e

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ApproxK
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveK
open GlobalTheory.CompanionTheory.KerUniq
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace msK
variable {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_21
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_22
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_23
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_25
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_27
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_29
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_32
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_33
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_35
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_36
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_37
namespace GlobalTheory.CompanionTheory.ApproxK
theorem _root_.solution (k : UK n) (A : Mat n) : nsq (A * k.1) = nsq A := by
  have h : k.1 * (k.1)ᴴ = 1 := Unitary.mul_star_self_of_mem k.2
  unfold nsq
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
end GlobalTheory.CompanionTheory.ApproxK
