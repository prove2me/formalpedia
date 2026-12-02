-- Prove2me | solution 1 for GroundTheory.Global.restrictNormal_ideleSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:29:32.983368+00:00
-- url     : https://prove2.me/submissions/8a53109f-8b99-455c-9b85-9dccc1934103

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Theorems.hex_57.hex_03.Thm_GroundTheory_Global_restrictNormal_localSymbol
import Theorems.hex_e4.hex_ce.Thm_GroundTheory_Global_restrictNormal_infiniteLocalSymbol
import Theorems.hex_a8.hex_03.Thm_GroundTheory_Global_continuous_ideleSymbol
import Theorems.hex_f3.hex_44.Thm_GroundTheory_Global_eq_ideleSymbol
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)]
  [IsMulCommutative (M ≃ₐ[K] M)]
namespace GroundTheory.Global
theorem _root_.solution (x : IdeleGroup K) :
    (ideleSymbol K M x).restrictNormal L = ideleSymbol K L x := by
  have h := eq_ideleSymbol L (ψ := (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).comp
      (ideleSymbol K M)) ((continuous_of_discreteTopology :
      Continuous (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)).comp (continuous_ideleSymbol M))
    (fun v a ↦ by
      rw [MonoidHom.comp_apply, ideleSymbol_finiteEmbedding]
      exact restrictNormal_localSymbol L M v a)
    (fun w a ↦ by
      rw [MonoidHom.comp_apply, ideleSymbol_infiniteEmbedding]
      exact restrictNormal_infiniteLocalSymbol L M w a)
  exact congrArg (fun f : IdeleGroup K →* (L ≃ₐ[K] L) ↦ f x) h
end GroundTheory.Global
