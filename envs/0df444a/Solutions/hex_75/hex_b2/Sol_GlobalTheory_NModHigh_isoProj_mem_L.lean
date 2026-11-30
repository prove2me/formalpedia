-- Prove2me | solution 1 for GlobalTheory.NModHigh.isoProj_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:44:42.010607+00:00
-- url     : https://prove2.me/submissions/bcd8405b-8729-4ad9-8760-d20103dca26a

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_9b.hex_a7.Thm_GlobalTheory_NModHigh_isoCoef_mem_A
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_BK_Descent_act_mem_ext
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext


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
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (c : ZMod e) {v : Vec K a ι}
    (hv : v ∈ P.L) : isoProj Δ c v ∈ P.L :=
  Submodule.sum_mem _ fun ζ _ =>
    P.smul_tot_mem_ext (isoCoef_mem_A c ζ) (Δ.act_mem_ext _ le_rfl rot_A hv)
end GlobalTheory.NModHigh
