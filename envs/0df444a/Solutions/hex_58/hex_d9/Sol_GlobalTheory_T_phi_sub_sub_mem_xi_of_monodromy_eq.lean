-- Prove2me | solution 1 for GlobalTheory.T.phi_sub_sub_mem_xi_of_monodromy_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:48:15.13497+00:00
-- url     : https://prove2.me/submissions/0d870a69-8168-43d7-805e-fd457f54922e

import Mathlib
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiSubSubMemXiOfMonodromyEq
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_18.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiSubSubMemXiOfMonodromyEqStatement
import Theorems.hex_00.hex_bc.Thm_GlobalTheory_BK_BKDat_phi_sub_sub_mem_xi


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ y ∈ D.Y, ∀ σ : Vec K a ι, D.conn σ = D.zeta y → ∃ d : D.D, D.phi σ - σ - D.phi y = D.xi d := by
  first | exact @GlobalTheory.BK.BKDat.phi_sub_sub_mem_xi | exact GlobalTheory.BK.BKDat.phi_sub_sub_mem_xi | (intros; apply GlobalTheory.BK.BKDat.phi_sub_sub_mem_xi <;> assumption)
end _root_.GlobalTheory.T
