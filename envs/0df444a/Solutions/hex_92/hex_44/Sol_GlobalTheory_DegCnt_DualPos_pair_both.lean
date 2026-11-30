-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.pair_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:51:39.993124+00:00
-- url     : https://prove2.me/submissions/344076cf-ebfe-41f3-9222-3ab743673321

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_DegCnt_DualPos_star_bd
import Theorems.hex_8b.hex_3e.Thm_GlobalTheory_DegCnt_DualPos_pair_left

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
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution (H : HermSpace K V) {c : Ideal R} (h1 : StarSt K (⊤ : Ideal R)) (hc : StarSt K c)
    {M : Submodule R V} {n m k : ℕ} {v w : V}
    (hv : v ∈ Bd (c ^ n) M) (hw : w ∈ Bd (c ^ m) M)
    (h : ∀ x ∈ M, ∀ y ∈ M, H.B x y ∈ Bd (c ^ k) (1 : Submodule R K)) :
    H.B v w ∈ Bd (c ^ (n + (m + k))) (1 : Submodule R K) := by
  refine pair_left H hv fun x hx => ?_
  rw [← H.herm]
  exact star_bd h1 hc (pair_left H hw fun y hy => h y hy x hx)
end GlobalTheory.DegCnt.DualPos
