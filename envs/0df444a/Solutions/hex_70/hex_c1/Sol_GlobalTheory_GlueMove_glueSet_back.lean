-- Prove2me | solution 1 for GlobalTheory.GlueMove.glueSet_back
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:12.725115+00:00
-- url     : https://prove2.me/submissions/97419762-31dd-4188-bdc7-0f605c59c4f8

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_c4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFrames
import Theorems.hex_8c.hex_28.Thm_GlobalTheory_GlueMove_gmap_symm_inf
import Theorems.hex_31.hex_b7.Thm_GlobalTheory_GlueMove_isLattice_gmap
import Theorems.hex_db.hex_64.Thm_GlobalTheory_GlueMove_isUnimodular_gmap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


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
private theorem portHelper45071c727552 (n : V ≃ₗ[K] V) (L : Submodule (𝓞 K) V) (x : V) :
    x ∈ Formalism.HermitianLatticesTheory.gmap n L ↔ n.symm x ∈ L := by
  simp only [Formalism.HermitianLatticesTheory.gmap, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨n.symm x, hx, n.apply_symm_apply x⟩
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
private theorem portHelpere5968aab24be (n : V ≃ₗ[K] V) (L : Submodule (𝓞 K) V) :
    Formalism.HermitianLatticesTheory.gmap n.symm (Formalism.HermitianLatticesTheory.gmap n L) = L := by
  ext x
  rw [GlobalTheory.GlueMove.portHelper45071c727552, GlobalTheory.GlueMove.portHelper45071c727552, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]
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
private theorem portHelpere10c07beb9e0 (h : V →ₗ⋆[K] V →ₗ[K] K) (n : V ≃ₗ[K] V) (hn : n ∈ Formalism.HermitianLatticesTheory.isom h) :
    n.symm ∈ Formalism.HermitianLatticesTheory.isom h := by
  have hiso : ∀ x y, h (n x) (n y) = h x y := hn
  intro x y
  rw [← hiso, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end Gen2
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
noncomputable section
open GlobalTheory GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem solution (h : V →ₗ⋆[K] V →ₗ[K] K) (n : V ≃ₗ[K] V) (hn : n ∈ Formalism.HermitianLatticesTheory.isom h)
    (U : Submodule K V) (M Λ : Submodule (𝓞 K) V)
    (hΛ : Λ ∈ GlueSet h (U.map (n : V →ₗ[K] V)) (Formalism.HermitianLatticesTheory.gmap n M)) :
    Formalism.HermitianLatticesTheory.gmap n.symm Λ ∈ GlueSet h U M := by
  obtain ⟨h1, h2, h3⟩ := hΛ
  exact ⟨isLattice_gmap n.symm Λ h1, isUnimodular_gmap h n.symm (GlobalTheory.GlueMove.portHelpere10c07beb9e0 h n hn) Λ h2,
    by rw [gmap_symm_inf, h3, GlobalTheory.GlueMove.portHelpere5968aab24be]⟩
