-- Prove2me | solution 1 for GlobalTheory.NormDescent.torsion_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:18.515705+00:00
-- url     : https://prove2.me/submissions/f5896961-afb8-4730-bf45-ca8cfeff1f64

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c1.hex_3b.Thm_GlobalTheory_FieldBaseChange_flat_spMap
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_FieldBaseChange_surjective_spMap
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
namespace GlobalTheory.NormDescent
theorem _root_.solution {k K : Type} [Field k] [Field K] {β : k →+* K} {D₀ : DegPre k} {D : DegPre K}
    (h : IsPullDeg β D₀ D) {n : ℕ} (hc : ∀ y, D.c y ^ n = 1) (y : D₀.X) : D₀.c y ^ n = 1 := by
  obtain ⟨x, rfl⟩ := h.xe.surjective y
  have := FieldBaseChange.flat_spMap β
  have := FieldBaseChange.surjective_spMap β
  have : Epi (spMap β) := Flat.epi_of_flat_of_surjective _
  let ρ : Over.mk ((𝟙_ (Over (Sp K))).hom ≫ spMap β) ⟶ 𝟙_ (Over (Sp k)) :=
    Over.homMk (spMap β) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have e : pushHom (pull_grp h) (𝟙_ _) (D.c x) = ρ ≫ D₀.c (h.xe x) := Over.OverMorphism.ext (h.c_pr x)
  have e' : ρ ≫ D₀.c (h.xe x) ^ n = ρ ≫ 1 := by
    rw [MonObj.comp_pow, ← e, ← map_pow, MonObj.comp_one]
    exact (congrArg _ (hc x)).trans (map_one _)
  exact Over.OverMorphism.ext ((cancel_epi (spMap β)).1 (congrArg (fun q => q.left) e'))
end GlobalTheory.NormDescent
