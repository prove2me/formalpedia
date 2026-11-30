-- Prove2me | solution 1 for GlobalTheory.Dict.SubJet.exists_EF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:13:29.227124+00:00
-- url     : https://prove2.me/submissions/b3f0964d-177a-4c36-9222-be68fb6d51e7

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslateJetNeZero
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_13.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBasisSpanEqOfCommensurable
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HermFormDiagonalEq
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CoeffEqZeroOfOrthonormal
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaSublatticeJetNeZero
import Theorems.hex_5a.hex_88.Thm_GlobalTheory_Dict_SubJet_mem_of_EF_mem_mul
import Theorems.hex_85.hex_c7.Thm_GlobalTheory_Dict_SelfTorus_nondeg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SubJet
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.SW GlobalTheory.SW.TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r} {L : Lt E r}
  {𝔐 : Ideal (𝓞 E)} {M : ℕ}
namespace GlobalTheory.Dict.SubJet
theorem _root_.solution {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (hs : IsSympl X bas) (hL : SelfD X L) (hM0 : M ≠ 0)
    (hM : 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)}) (φ : (𝔐 • L : Lt E r) →+ ℤ) :
    ∃ u ∈ 𝔐 • L, ∀ v : (𝔐 • L : Lt E r), EF X u v = M * φ v := by
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    (𝔐 • L : Lt E r).subtype.toAddMonoidHom (𝔐 • L : Lt E r).injective_subtype
    ((AddMonoidHom.mulLeft (M : ℚ)).comp ((Int.castAddHom ℚ).comp φ))
  let u := (LinearMap.BilinForm.toDual _ (SelfTorus.nondeg hs)).symm F.toRatLinearMap
  have hu (v : (𝔐 • L : Lt E r)) : EF X u v = M * φ v :=
    (LinearMap.BilinForm.apply_toDual_symm_apply (hB := SelfTorus.nondeg hs) F.toRatLinearMap v).trans
      (DFunLike.congr_fun hF v)
  exact ⟨u, mem_of_EF_mem_mul hL hM0 hM fun y hy => ⟨_, hu ⟨y, hy⟩⟩, hu⟩
end GlobalTheory.Dict.SubJet
