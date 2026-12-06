-- Prove2me | solution 1 for GlobalTheory.T.glueUnimodularLatticeReps_move_isometry_frames
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:29:03.264359+00:00
-- url     : https://prove2.me/submissions/89cf1e4a-1f6a-4f58-b17c-8bcae325ef47

import Mathlib
import Definitions.hex_c4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFrames
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFramesStatement
import Theorems.hex_b2.hex_7f.Thm_GlobalTheory_GlueMove_card_stabFix_move
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_GlueMove_glueSet_back
import Theorems.hex_5d.hex_f9.Thm_GlobalTheory_GlueMove_glueSet_move
import Theorems.hex_e3.hex_fa.Thm_GlobalTheory_GlueMove_gmap_gmap_symm
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_GlueMove_gmap_injective
import Theorems.hex_23.hex_d6.Thm_GlobalTheory_GlueMove_mmof_move
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_GlueMove_upair_move
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen2
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen2
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen2
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen2
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen2
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen2
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen2
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen2
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen2
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen2
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
section Gen2
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem isGlueReps_move (h : V →ₗ⋆[K] V →ₗ[K] K) (n : V ≃ₗ[K] V) (hn : n ∈ Formalism.HermitianLatticesTheory.isom h)
    (U : Submodule K V) (M : Submodule (𝓞 K) V) (s : Finset (Submodule (𝓞 K) V))
    (hs : IsGlueReps h U M s) :
    IsGlueReps h (U.map (n : V →ₗ[K] V)) (Formalism.HermitianLatticesTheory.gmap n M) (s.image (Formalism.HermitianLatticesTheory.gmap n)) := by
  obtain ⟨hs1, hs2, hs3⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro Λ hΛ
    obtain ⟨Λ₀, h₀, rfl⟩ := Finset.mem_image.mp hΛ
    exact glueSet_move h n hn U M Λ₀ (hs1 Λ₀ h₀)
  · intro Λ hΛ
    obtain ⟨Λ₀, ⟨h₀, g, hg, hgΛ⟩, huniq⟩ := hs2 _ (glueSet_back h n hn U M Λ hΛ)
    refine ⟨Formalism.HermitianLatticesTheory.gmap n Λ₀, ⟨Finset.mem_image_of_mem _ h₀, n * g * n.symm,
      isomFix_conj h n hn U g hg, ?_⟩, ?_⟩
    · rw [gmap_conj, hgΛ, gmap_gmap_symm]
    · rintro Λ₂ ⟨hΛ₂, g₂, hg₂, hg₂Λ⟩
      obtain ⟨Λ₃, h₃, rfl⟩ := Finset.mem_image.mp hΛ₂
      have key : Λ₃ = Λ₀ := huniq Λ₃ ⟨h₃, n.symm * g₂ * n, isomFix_unconj h n hn U g₂ hg₂,
        by rw [gmap_unconj, hg₂Λ]⟩
      rw [key]
  · intro Λ hΛ
    obtain ⟨Λ₀, h₀, rfl⟩ := Finset.mem_image.mp hΛ
    haveI : Finite (stabFix h U Λ₀) := (hs3 Λ₀ h₀).to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (stabEquiv h n hn U Λ₀))
end Gen2
end GlobalTheory.GlueMove
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
theorem glue_move : ∀ (D : D7) (T T' : D.host.E) (F G : LFlag (VS D) D.R.rS T) (F' G' : LFlag (VS D) D.R.rS T') (n : GV D), n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → (∀ a, frame G a = n (frame F a)) → (∀ a, frame G' a = n (frame F' a)) → ∀ s : Finset (LV D), Glue F F' s → ∃ s' : Finset (LV D), Glue G G' s' ∧ glueSum G G' s' = glueSum F F' s := by
  intro D T T' F G F' G' n hn hG hG' s hs
  refine ⟨s.image (Formalism.HermitianLatticesTheory.gmap n), ?_, ?_⟩
  · unfold GlobalTheory.GenMass.Glue at hs ⊢
    rw [upair_move F G F' G' n hG hG', mmof_move F G F' G' n hG hG']
    exact isGlueReps_move _ n hn _ _ _ hs
  · unfold GlobalTheory.GenMass.glueSum
    rw [Finset.sum_image (fun x _ y _ hxy => gmap_injective n hxy)]
    refine Finset.sum_congr rfl fun Λ _ => ?_
    rw [upair_move F G F' G' n hG hG', card_stabFix_move _ n hn]
end GlobalTheory.GlueMove
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T T' : D.host.E) (F G : LFlag (VS D) D.R.rS T) (F' G' : LFlag (VS D) D.R.rS T') (n : GV D), n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → (∀ a, frame G a = n (frame F a)) → (∀ a, frame G' a = n (frame F' a)) → ∀ s : Finset (LV D), Glue F F' s → ∃ s' : Finset (LV D), Glue G G' s' ∧ glueSum G G' s' = glueSum F F' s := by
  first | exact @GlobalTheory.GlueMove.glue_move | exact GlobalTheory.GlueMove.glue_move | (intros; apply GlobalTheory.GlueMove.glue_move <;> assumption)
