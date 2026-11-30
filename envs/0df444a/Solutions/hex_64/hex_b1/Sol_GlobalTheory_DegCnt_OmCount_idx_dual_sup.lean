-- Prove2me | solution 1 for GlobalTheory.DegCnt.OmCount.idx_dual_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:53.497138+00:00
-- url     : https://prove2.me/submissions/b89ffbac-5822-44cd-afa7-babe72c686b8

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_72.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStarStableIdealAbsorbingMinorsStatement
import Definitions.hex_97.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardLatticesNearReferenceLatticeLeStatement
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardSublatticesDefiniteQuotientNormalFormLeStatement
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardUnimodularHermGluingsLeStatement
import Definitions.hex_64.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummaryStatement
import Definitions.hex_15.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonUnipotentStabiliserPreservesTermsAndDatumStatement
import Definitions.hex_4a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitiveStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_95.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairExistsUnipotentSplitLatticeStatement
import Definitions.hex_ff.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormExistsConjNearReferenceStatement
import Definitions.hex_72.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexNeZero
import Definitions.hex_c9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitTermWeightLeNearReferenceLatticeStatement
import Definitions.hex_3d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairOmSumSameDatumLe
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_HermLat_isIntegralLat_iff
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.OmCount
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]
namespace GlobalTheory.DegCnt.OmCount
theorem _root_.solution (H : HermSpace K V) (W I : Submodule K V) (A : Submodule R V) (hA : A ≤ rs R W)
    (hWI : W ⊓ I = ⊥) (h1 : ∀ x ∈ W ⊔ I, ∀ y ∈ I, H.B x y = 0) (h2 : ∀ x ∈ W ⊔ I, ∀ y ∈ I, H.B y x = 0)
    (hint : IsIntegralLat H A) :
    idx (dual H (A ⊔ rs R I)) (A ⊔ rs R I) = idx (dual H A) A := by
  have hsp : Submodule.span K (A : Set V) ≤ W := Submodule.span_le.2 hA
  have hdW : dual H A ≤ rs R W := fun y hy => hsp ((mem_dual_iff H A y).1 hy).1
  have hAd : A ≤ dual H A := fun y hy => (mem_dual_iff H A y).2
    ⟨Submodule.subset_span hy, fun x hx => (isIntegralLat_iff H A).1 hint y hy x hx⟩
  have hspan : Submodule.span K ((A ⊔ rs R I : Submodule R V) : Set V) = Submodule.span K (A : Set V) ⊔ I := by
    apply le_antisymm
    · rw [Submodule.span_le]
      have : A ⊔ rs R I ≤ rs R (Submodule.span K (A : Set V) ⊔ I) :=
        sup_le (fun x hx => Submodule.mem_sup_left (Submodule.subset_span hx))
          (fun x hx => Submodule.mem_sup_right hx)
      exact this
    · exact sup_le (Submodule.span_mono fun x hx => Submodule.mem_sup_left hx)
        (fun x hx => Submodule.subset_span (Submodule.mem_sup_right hx))
  have hd : dual H (A ⊔ rs R I) = dual H A ⊔ (A ⊔ rs R I) := by
    rw [← sup_assoc, sup_eq_left.2 hAd]
    apply le_antisymm
    · intro y hy
      obtain ⟨hy1, hy2⟩ := (mem_dual_iff H _ y).1 hy
      rw [hspan] at hy1
      obtain ⟨a, ha, i, hi, rfl⟩ := Submodule.mem_sup.1 hy1
      refine Submodule.add_mem_sup ((mem_dual_iff H A a).2 ⟨ha, fun x hx => ?_⟩) hi
      have := hy2 x (Submodule.mem_sup_left hx)
      rwa [map_add, LinearMap.add_apply, h2 x (Submodule.mem_sup_left (hA hx)) i hi, add_zero] at this
    · intro y hy
      obtain ⟨a, ha, i, hi, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨ha1, ha2⟩ := (mem_dual_iff H A a).1 ha
      refine (mem_dual_iff H _ _).2 ⟨?_, fun x hx => ?_⟩
      · rw [hspan]; exact Submodule.add_mem_sup ha1 hi
      · obtain ⟨a', ha', i', hi', rfl⟩ := Submodule.mem_sup.1 hx
        rw [map_add, h1 (a + i) (Submodule.add_mem_sup (hsp ha1) hi) i' hi', add_zero, map_add,
          LinearMap.add_apply, h2 a' (Submodule.mem_sup_left (hA ha')) i hi, add_zero]
        exact ha2 a' ha'
  have hinf : (A ⊔ rs R I) ⊓ dual H A = A := by
    rw [sup_inf_assoc_of_le _ hAd, sup_eq_left]
    intro x hx
    have : x ∈ W ⊓ I := ⟨hdW hx.2, hx.1⟩
    rw [hWI, Submodule.mem_bot] at this
    rw [this]; exact A.zero_mem
  unfold idx
  rw [hd, Submodule.sup_toAddSubgroup (dual H A), AddSubgroup.relIndex_sup_right,
    ← AddSubgroup.inf_relIndex_right]
  congr 1
  exact congrArg Submodule.toAddSubgroup hinf
end GlobalTheory.DegCnt.OmCount
