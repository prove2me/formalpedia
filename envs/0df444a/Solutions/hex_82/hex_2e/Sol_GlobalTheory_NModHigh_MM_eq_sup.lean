-- Prove2me | solution 1 for GlobalTheory.NModHigh.MM_eq_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:53:26.692241+00:00
-- url     : https://prove2.me/submissions/cf97dc33-df97-4f3b-8a64-ab59547e05e6

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_72.hex_3d.Thm_GlobalTheory_NModHigh_MMHigh_le_MM
import Theorems.hex_29.hex_27.Thm_GlobalTheory_NModHigh_L_le_MM
import Theorems.hex_95.hex_5d.Thm_GlobalTheory_NModHigh_MM_le_sup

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
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a]
variable [NeZero e]
namespace GlobalTheory.NModHigh
theorem _root_.solution (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι) :
    P.MM.restrictScalars O = P.L.restrictScalars O ⊔ MMHigh P :=
  le_antisymm (fun _ hv => MM_le_sup hR P hv)
    (sup_le (fun _ hv => L_le_MM P hv) (fun _ hv => MMHigh_le_MM P hv))
end GlobalTheory.NModHigh
