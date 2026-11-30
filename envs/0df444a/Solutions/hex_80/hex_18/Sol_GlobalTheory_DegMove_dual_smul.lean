-- Prove2me | solution 1 for GlobalTheory.DegMove.dual_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:20.762873+00:00
-- url     : https://prove2.me/submissions/d1c549d2-af4b-42ca-ad12-ddc1c790f363

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_DegMove_ext_smul
import Theorems.hex_fd.hex_62.Thm_GlobalTheory_DegMove_memR
import Theorems.hex_ba.hex_19.Thm_GlobalTheory_DegMove_span_smul
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_d9.hex_0f.Thm_GlobalTheory_HermLat_mem_isomGrp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegMove
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {H : HermSpace K V} {r : ℕ} {s : V ≃ₗ[K] V}
namespace GlobalTheory.DegMove
theorem _root_.solution (hs : s ∈ isomGrp H) (A : Submodule R V) : dual H (s • A) = s • dual H A := by
  refine ext_smul s fun x => ?_
  rw [mem_dual_iff, mem_dual_iff, span_smul, mem_iff, s.surjective.forall]
  refine and_congr_right fun _ => forall_congr' fun y => ?_
  rw [memR, LinearEquiv.smul_def, (mem_isomGrp H s).1 hs]
end GlobalTheory.DegMove
