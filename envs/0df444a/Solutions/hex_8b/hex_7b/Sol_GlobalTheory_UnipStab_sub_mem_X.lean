-- Prove2me | solution 1 for GlobalTheory.UnipStab.sub_mem_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:42.000826+00:00
-- url     : https://prove2.me/submissions/8f64db85-5fec-47b8-b966-ae0c89c9294d

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Theorems.hex_94.hex_90.Thm_GlobalTheory_UnipStab_e_mem_X
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.UnipStab
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (F : FlagD H r)
variable {F}
namespace GlobalTheory.UnipStab
theorem _root_.solution {g : V →ₗ[K] V} (hg : F.InN g) {S : Submodule K V} (hS : F.X ≤ S) {y : V}
    (hy : y ∈ perp H S) : g y - y ∈ F.X := by
  refine hg.2.2.2 y fun a => ?_
  rw [← H.herm, (mem_perp_iff H S y).1 hy _ (hS (e_mem_X F a)), star_zero]
end GlobalTheory.UnipStab
