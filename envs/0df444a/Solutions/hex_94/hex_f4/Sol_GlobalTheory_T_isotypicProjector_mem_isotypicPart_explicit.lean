-- Prove2me | solution 1 for GlobalTheory.T.isotypicProjector_mem_isotypicPart_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:34.841582+00:00
-- url     : https://prove2.me/submissions/d23a1238-5156-4485-9146-6698412ea4e6

import Mathlib
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicit
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicitStatement
import Theorems.hex_20.hex_f8.Thm_P2M_GlobalTheory_CokerL_isoProj_mem_isotypic__ed6ac22b61ae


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (P : PhiMod O K l e a ι) (Δ : Descent P) (c : ZMod e) (v : Vec K a ι), GlobalTheory.CokerL.isoProj Δ c v ∈ Δ.isotypic c := by
  first | exact @GlobalTheory.CokerL.isoProj_mem_isotypic' | exact GlobalTheory.CokerL.isoProj_mem_isotypic' | (intros; apply GlobalTheory.CokerL.isoProj_mem_isotypic' <;> assumption)
end _root_.GlobalTheory.T
