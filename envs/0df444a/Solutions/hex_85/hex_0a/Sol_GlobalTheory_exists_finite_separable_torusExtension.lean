-- Prove2me | solution 1 for GlobalTheory.exists_finite_separable_torusExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:31:07.794721+00:00
-- url     : https://prove2.me/submissions/96428788-a91f-4d0a-bf40-319cb5cd25fb

import Mathlib
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Definitions.hex_6d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibre
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_d6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparable
import Theorems.hex_16.hex_4a.Thm_GlobalTheory_InsepDescent_nonempty_torusExtension
import Theorems.hex_d5.hex_6e.Thm_GlobalTheory_FieldModel_exists_baseChange
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_8b.hex_f1.Thm_GlobalTheory_Retract_exists_baseChange
import Theorems.hex_09.hex_40.Thm_GlobalTheory_Retract_quasiCompact
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_43.hex_52.Thm_GlobalTheory_exists_finite_torusExtension
import Theorems.hex_e7.hex_e5.Thm_GlobalTheory_exists_splitExt_isGt_of_torusExtension
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.SplitTorus
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [Field k] (G : Over (Sp k)) [GrpObj G],
    IsSemiAbelian G → ∃ (k' : Type) (_ : Field k') (_ : Algebra k k'), FiniteDimensional k k' ∧
      Algebra.IsSeparable k k' ∧ Nonempty (TorusExtension ((Over.pullback (spMap (algebraMap k k'))).obj G)) := by
  intro k _ G _ hG
  have := hG.smooth
  have := hG.comm
  obtain ⟨K, hK, T⟩ := exists_finite_torusExtension k (AlgebraicClosure k) G inferInstance hG.quasiCompact
    hG.separated (hG.fibres _ _)
  obtain ⟨E, ⟨d⟩⟩ := exists_splitExt_isGt_of_torusExtension _ _ T
  have := E.free
  have := E.finite
  let k' := separableClosure k K
  have h' := IsSemiAbelian.pullback (spMap (algebraMap k k')) G hG
  have : FiniteDimensional k' K := Module.Finite.of_restrictScalars_finite k k' K
  have e := FieldModel.spMap_comp (IsScalarTower.algebraMap_eq k k' K).symm
  have HG := isGrpPullback_pullback G (spMap (algebraMap k K))
  obtain ⟨F, h₁, h₂⟩ := FieldModel.exists_baseChange (X := (Over.pullback (spMap (algebraMap k K))).obj G) (X₀ := G)
    e HG.1
  exact ⟨k', inferInstance, inferInstance, inferInstance, inferInstance,
    InsepDescent.nonempty_torusExtension ⟨h'.comm, h'.smooth, h'.separated, h'.quasiCompact, h'.geomConnected⟩
      ((isGrpPullback_pullback G (spMap (algebraMap k k'))).cancel (HG.congr e.symm h₁.symm) h₂.w)
      (TQ.ofGtDatum d)⟩
end GlobalTheory
