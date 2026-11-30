-- Prove2me | solution 1 for GlobalTheory.T.phi_mem_invertedPrime_lattice_of_mem_eisensteinInvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:37.147632+00:00
-- url     : https://prove2.me/submissions/234a0ba7-9ae3-4813-8268-44212a986142

import Mathlib
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedPrimeLatticeOfMemEisensteinInvaria
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_70.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedPrimeLatticeOfMemEisensteinInvariaStatement
import Theorems.hex_ba.hex_c4.Thm_GlobalTheory_BK_phi_mem_MMl_of_mem_Y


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ y ∈ D.Y, D.phi y ∈ D.MMl := by
  first | exact @GlobalTheory.BK.phi_mem_MMl_of_mem_Y | exact GlobalTheory.BK.phi_mem_MMl_of_mem_Y | (intros; apply GlobalTheory.BK.phi_mem_MMl_of_mem_Y <;> assumption)
end _root_.GlobalTheory.T
