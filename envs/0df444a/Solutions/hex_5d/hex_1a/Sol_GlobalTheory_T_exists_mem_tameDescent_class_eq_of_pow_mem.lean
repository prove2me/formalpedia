-- Prove2me | solution 1 for GlobalTheory.T.exists_mem_tameDescent_class_eq_of_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:11.134477+00:00
-- url     : https://prove2.me/submissions/24fa1b73-0b92-4e25-b60c-7cf8a0ec5d4c

import Mathlib
import Definitions.hex_9f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMem
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_88.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMemStatement
import Theorems.hex_bd.hex_36.Thm_P2M_GlobalTheory_LcImage_exists_mem_Y__Lc_cls_eq_c14f70af0948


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H) (U : Finset ℤ) (N : ℕ), D.jumps ⊆ U → U ⊆ Finset.Icc (-(η : ℤ)) H → U.card ≤ N + 1 → η < H → H + η < l → 10 * H + 2 ≤ l → ∀ c : ℕ, ∀ w ∈ D.Zl, (l : K) ^ c • D.Lc w ∈ D.Z → ∃ y ∈ D.Y', D.Lc (D.cls y) = (l : K) ^ (c + η + (N + 1) * η) • D.Lc w := by
  first | exact @GlobalTheory.LcImage.exists_mem_Y'_Lc_cls_eq | exact GlobalTheory.LcImage.exists_mem_Y'_Lc_cls_eq | (intros; apply GlobalTheory.LcImage.exists_mem_Y'_Lc_cls_eq <;> assumption)
end _root_.GlobalTheory.T
