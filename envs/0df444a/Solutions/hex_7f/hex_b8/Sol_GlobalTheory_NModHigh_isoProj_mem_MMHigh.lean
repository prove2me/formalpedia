-- Prove2me | solution 1 for GlobalTheory.NModHigh.isoProj_mem_MMHigh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:55:46.633273+00:00
-- url     : https://prove2.me/submissions/1355e16c-e3eb-4dd0-83cc-898c28a5d85e

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_9b.hex_a7.Thm_GlobalTheory_NModHigh_isoCoef_mem_A
import Theorems.hex_09.hex_a8.Thm_GlobalTheory_NModHigh_smulTot_mem_MMHigh
import Theorems.hex_fc.hex_fd.Thm_GlobalTheory_NModHigh_act_mem_MMHigh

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
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_404
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (c : ZMod e)
    {v : Vec K a ι} (hv : v ∈ MMHigh P) : isoProj Δ c v ∈ MMHigh P :=
  Submodule.sum_mem _ fun ζ _ => smulTot_mem_MMHigh P (isoCoef_mem_A c ζ) (act_mem_MMHigh Δ _ hv)
end GlobalTheory.NModHigh
