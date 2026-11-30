-- Prove2me | solution 1 for GlobalTheory.DegCnt.PosJ.vec_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:21:51.308163+00:00
-- url     : https://prove2.me/submissions/741a5042-52c1-4db1-88ac-fdee0abf589b

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsProdDenominatorUnitriangularFactors
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Theorems.hex_43.hex_6c.Thm_GlobalTheory_DegCnt_PosJ_ej_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PosJ
open GlobalTheory.HL Matrix
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] (H : HermSpace K V) {j : ℕ}
variable {H} {r : ℕ}
namespace GlobalTheory.DegCnt.PosJ
theorem _root_.solution (F : FlagD H r) (hj : j ≤ r) {S : Matrix (Fin j) (Fin j) K} (hS : IsUni S) (a : Fin j) :
    vec (ej F hj) S a - ej F hj a ∈ F.Xa a := by
  rw [vec, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hS.2, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun b hb => ?_
  rcases lt_or_gt_of_ne (Finset.mem_erase.1 hb).1 with h4 | h4
  · exact Submodule.smul_mem _ _ (ej_mem F hj b h4)
  · rw [hS.1 _ _ h4, zero_smul]; exact Submodule.zero_mem _
end GlobalTheory.DegCnt.PosJ
