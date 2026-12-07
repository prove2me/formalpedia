-- Prove2me | solution 2 for Ad3.S.PLB.sum_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:39.053268+00:00
-- url     : https://prove2.me/submissions/0babc789-9135-40cf-9df4-ba5a96975db5

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.PLB
theorem solution (q : ℕ) (f : ℕ → ℂ) (hper : ∀ n, f (n + q) = f n) (n : ℕ) :
    ∑ j ∈ Finset.range q, f (n + j + 1) = ∑ j ∈ Finset.range q, f (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases q with
    | zero => simp
    | succ q' =>
      rw [← ih]
      have h1 : ∑ j ∈ Finset.range (q' + 1), f (m + 1 + j + 1) =
          (∑ j ∈ Finset.range q', f (m + 1 + j + 1)) + f (m + 1 + q' + 1) :=
        Finset.sum_range_succ _ q'
      have h2 : ∑ j ∈ Finset.range (q' + 1), f (m + j + 1) =
          f (m + 0 + 1) + ∑ j ∈ Finset.range q', f (m + (j + 1) + 1) := by
        rw [Finset.sum_range_succ']
        ring_nf
      rw [h1, h2]
      have h3 : f (m + 1 + q' + 1) = f (m + 0 + 1) := by
        have : m + 1 + q' + 1 = (m + 0 + 1) + (q' + 1) := by omega
        rw [this, hper]
      rw [h3, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
