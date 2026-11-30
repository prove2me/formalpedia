-- Prove2me | solution 1 for GlobalTheory.DegCnt.ToLift.intLat_latIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:36.827348+00:00
-- url     : https://prove2.me/submissions/50e1d801-965f-4b1c-abc0-c754084debbe

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_86.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIotaStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTerm
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_DegCnt_ToLift_exists_proj
import Theorems.hex_1d.hex_2e.Thm_GlobalTheory_DegCnt_ToLift_dual_latIn
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_DegCnt_DelScale_idx_eq
import Theorems.hex_b3.hex_4f.Thm_GlobalTheory_DegCnt_DelScale_idx_latIn
import Theorems.hex_7e.hex_cb.Thm_GlobalTheory_DegCnt_DelScale_latIn_isLattice
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_DegCnt_DelScale_le_of_latMod
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff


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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
namespace GlobalTheory.DegCnt.ToLift
theorem _root_.solution (hS : S = C ⊔ I) (hd : C ⊓ I = ⊥) (H : HermSpace K V) (H' : HermSpace K C)
    (hH : ∀ x y, H'.B x y = H.B x y) (ho : ∀ y ∈ S, ∀ i ∈ I, H.B y i = 0) {M : Submodule (𝓞 K) V}
    (hM : IsLatMod M S I) (hi : ∀ x ∈ M, ∀ y ∈ M, H.B x y ∈ (1 : Submodule (𝓞 K) K)) :
    IsIntLat H'.B.flip (latIn C M) ∧ (discN H'.B.flip (latIn C M) : ℝ) = del H M ^ 2 := by
  obtain ⟨p, hpC, hpI, hpI0, hpC1⟩ := exists_proj hS hd
  have hCS : C ≤ S := hS ▸ le_sup_left
  obtain ⟨hID, hDS, hDeq⟩ := dual_latIn hS H H' hH ho hM
  obtain ⟨hIM, hMS⟩ := le_of_latMod hM
  have hMD : M ≤ dual H M := by
    intro x hx
    rw [GlobalTheory.HermLat.mem_dual_iff, hM.2]
    exact ⟨hM.2 ▸ Submodule.subset_span hx, fun y hy => hi x hx y hy⟩
  refine ⟨?_, ?_⟩
  · unfold GlobalTheory.Mass.IsIntLat
    refine ⟨latIn_isLattice p hCS hpC hpI hpI0 hpC1 hM, ?_⟩
    intro x hx y hy
    rw [LinearMap.flip_apply, hH]
    exact hi _ hy _ hx
  · have h1 : GlobalTheory.HermLat.idx M (dual H M) = 1 := by
      show (dual H M).toAddSubgroup.relIndex M.toAddSubgroup = 1
      exact AddSubgroup.relIndex_eq_one.2 ((Submodule.toAddSubgroup_le _ _).2 hMD)
    unfold GlobalTheory.Mass.discN
    rw [← hDeq, ← idx_eq, idx_latIn p hpC hpI hID hDS hIM]
    unfold GlobalTheory.HermLat.del GlobalTheory.HermLat.gidx
    rw [h1, Nat.cast_one, div_one, Real.sq_sqrt (Nat.cast_nonneg _)]
end GlobalTheory.DegCnt.ToLift
