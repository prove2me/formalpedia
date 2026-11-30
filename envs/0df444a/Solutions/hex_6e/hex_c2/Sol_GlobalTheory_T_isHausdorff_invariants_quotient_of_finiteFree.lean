-- Prove2me | solution 1 for GlobalTheory.T.isHausdorff_invariants_quotient_of_finiteFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:44:30.85878+00:00
-- url     : https://prove2.me/submissions/cfda3a9d-9463-4f5b-b128-dec7e5b3c4e9

import Mathlib
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_bd.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFreeStatement
import Theorems.hex_45.hex_e7.Thm_GlobalTheory_InertiaEigenvalues_isHausdorff_Z_of_finiteFree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.FiniteFree D → IsHausdorff (Ideal.span {(l : O)}) D.Z := by
  first | exact @GlobalTheory.InertiaEigenvalues.isHausdorff_Z_of_finiteFree | exact GlobalTheory.InertiaEigenvalues.isHausdorff_Z_of_finiteFree | (intros; apply GlobalTheory.InertiaEigenvalues.isHausdorff_Z_of_finiteFree <;> assumption)
end _root_.GlobalTheory.T
