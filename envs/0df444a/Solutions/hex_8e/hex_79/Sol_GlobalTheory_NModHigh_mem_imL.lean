-- Prove2me | solution 1 for GlobalTheory.NModHigh.mem_imL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:29:12.552068+00:00
-- url     : https://prove2.me/submissions/a176a2e9-4396-401d-8ecc-7ca08d6763e6

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree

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
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [NeZero e]
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q) {y : Vec K a ι}
    (hy : y ∈ P.L) : F.app y ∈ F.imL.restrictScalars O :=
  (Submodule.restrictScalars_mem O _ _).2 (Submodule.mem_map.2 ⟨y, hy, rfl⟩)
end GlobalTheory.NModHigh
