-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.finrank_Xa_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:32.307194+00:00
-- url     : https://prove2.me/submissions/661c8d8e-ba80-4fe3-b341-46c2bfd84de1

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
import Theorems.hex_a7.hex_25.Thm_GlobalTheory_DegCnt_FrameCramer_e_mem
import Theorems.hex_dc.hex_08.Thm_GlobalTheory_DegCnt_FrameCramer_exists_coord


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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open GlobalTheory.DegCnt.Kill GlobalTheory.DegCnt.FrameCramer
variable {H : HermSpace K V} {r : ℕ}
omit [NumberField K] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution (F : FlagD H r) {j : ℕ} (hj : j ≤ r) : Module.finrank K (F.Xa j) ≤ j := by
  have : F.Xa j = Submodule.span K (Set.range fun b : Fin j => F.e (Fin.castLE (hj.trans (Nat.le_succ r)) b)) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact e_mem F hj b))
    obtain ⟨c, -, rfl⟩ := exists_coord F hj le_rfl hx
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  rw [this]
  exact (finrank_range_le_card (R := K) fun b : Fin j => F.e (Fin.castLE (hj.trans (Nat.le_succ r)) b)).trans
    (Fintype.card_fin j).le
end GlobalTheory.DegCnt.InnerIndex
