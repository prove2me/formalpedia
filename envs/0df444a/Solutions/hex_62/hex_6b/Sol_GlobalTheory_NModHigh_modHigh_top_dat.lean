-- Prove2me | solution 1 for GlobalTheory.NModHigh.modHigh_top_dat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:23:02.233814+00:00
-- url     : https://prove2.me/submissions/aada527a-faaf-4f60-90a6-a2aad74cfd2a

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_5e.hex_0a.Thm_GlobalTheory_NModHigh_modHigh_top
import Theorems.hex_83.hex_4b.Thm_GlobalTheory_BK_BKDat_exists_conn_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ}
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (D : BKDat O K l e a ι η H) :
    ModHigh D.toPhiMod ⊤ :=
  modHigh_top hR D.toPhiMod fun _ hm => D.exists_conn_eq hm
end GlobalTheory.NModHigh
