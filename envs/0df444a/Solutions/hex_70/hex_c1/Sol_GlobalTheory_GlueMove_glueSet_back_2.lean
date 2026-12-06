-- Prove2me | solution 2 for GlobalTheory.GlueMove.glueSet_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:41.327618+00:00
-- url     : https://prove2.me/submissions/8072ba90-9fa1-4bcc-a983-880704307f75

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_c4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFrames
import Theorems.hex_31.hex_b7.Thm_GlobalTheory_GlueMove_isLattice_gmap
import Theorems.hex_8c.hex_28.Thm_GlobalTheory_GlueMove_gmap_symm_inf
import Theorems.hex_db.hex_64.Thm_GlobalTheory_GlueMove_isUnimodular_gmap
import Theorems.hex_a4.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_isLattice_gmap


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
namespace GlobalTheory.GlueMove
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (n : V ≃ₗ[K] V) (hn : n ∈ Formalism.HermitianLatticesTheory.isom h)
    (U : Submodule K V) (M Λ : Submodule (𝓞 K) V)
    (hΛ : Λ ∈ GlueSet h (U.map (n : V →ₗ[K] V)) (Formalism.HermitianLatticesTheory.gmap n M)) :
    Formalism.HermitianLatticesTheory.gmap n.symm Λ ∈ GlueSet h U M := by
  obtain ⟨h1, h2, h3⟩ := hΛ
  exact ⟨isLattice_gmap n.symm Λ h1, isUnimodular_gmap h n.symm (symm_mem_isom h n hn) Λ h2,
    by rw [gmap_symm_inf, h3, gmap_symm_gmap]⟩
end GlobalTheory.GlueMove
