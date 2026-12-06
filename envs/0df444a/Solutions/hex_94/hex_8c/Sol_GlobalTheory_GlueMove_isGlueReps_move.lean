-- Prove2me | solution 1 for GlobalTheory.GlueMove.isGlueReps_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:38.449272+00:00
-- url     : https://prove2.me/submissions/0c50b522-b905-4b3e-9511-1135d3bf8dae

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_c4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFrames
import Theorems.hex_e3.hex_fa.Thm_GlobalTheory_GlueMove_gmap_gmap_symm
import Theorems.hex_5d.hex_f9.Thm_GlobalTheory_GlueMove_glueSet_move
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_GlueMove_glueSet_back
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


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
end GlobalTheory.GlueMove
