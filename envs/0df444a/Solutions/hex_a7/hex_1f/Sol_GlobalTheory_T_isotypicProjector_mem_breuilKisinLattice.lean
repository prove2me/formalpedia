-- Prove2me | solution 1 for GlobalTheory.T.isotypicProjector_mem_breuilKisinLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:36:04.380643+00:00
-- url     : https://prove2.me/submissions/3ebed922-61f3-4306-b3d6-07fa21d84eb8

import Mathlib
import Definitions.hex_cf.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemBreuilKisinLattice
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_65.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemBreuilKisinLatticeStatement
import Theorems.hex_2c.hex_51.Thm_GlobalTheory_CokerL_isoProj_mem_L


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (P : PhiMod O K l e a ι) (Δ : Descent P) (c : ZMod e) (v : Vec K a ι), v ∈ P.L → GlobalTheory.CokerL.isoProj Δ c v ∈ P.L := by
  first | exact @GlobalTheory.CokerL.isoProj_mem_L | exact GlobalTheory.CokerL.isoProj_mem_L | (intros; apply GlobalTheory.CokerL.isoProj_mem_L <;> assumption)
end _root_.GlobalTheory.T
