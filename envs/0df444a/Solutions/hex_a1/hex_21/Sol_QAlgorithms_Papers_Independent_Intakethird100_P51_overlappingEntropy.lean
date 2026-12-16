-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.overlappingEntropy
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:12:57.346012+00:00
-- url     : https://prove2.me/submissions/95752ef4-4c5e-4279-beee-d11976315c10

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_90.hex_a3.Thm_QAlgorithms_Papers_Independent_Next46_P23_entropy_properties
import Theorems.hex_99.hex_fe.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_strongSubadditivity
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

open QAlgorithms.Papers.Independent.Next46.P23 (entropy_properties)

theorem solution {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C] (rho : Mat (A × (B × C))) (h : FaithfulDensity rho) :
    entropy rho ≤ entropy (marginalAB rho) + entropy (traceLeft rho) := by
  let r := traceRight (traceLeft rho)
  have e : r = ∑ a : A, ∑ c : C, rho.submatrix (fun b => (a,b,c)) (fun b => (a,b,c)) := by
    ext i j
    simp [r, traceRight, traceLeft, Matrix.sum_apply]
    rw [Finset.sum_comm]
  have pr : r.PosSemidef := by
    rw [e]
    exact posSemidef_sum _ fun a _ => posSemidef_sum _ fun c _ =>
      h.1.posSemidef.submatrix _
  have tr : r.trace = 1 := by
    rw [← h.2]
    simp only [r, traceRight, traceLeft, Matrix.trace, diag_apply, of_apply, Fintype.sum_prod_type]
    simp_rw [show ∀ b, ∑ c, ∑ a, rho (a,b,c) (a,b,c) = ∑ a, ∑ c, rho (a,b,c) (a,b,c) from
      fun b => Finset.sum_comm]
    rw [Finset.sum_comm]
  have hn := ((entropy_properties (I := B)).2.1 r ⟨pr,tr⟩).1
  have hs := (strongSubadditivity rho h).1
  unfold ssaGap at hs
  unfold r at hn
  linarith

end
