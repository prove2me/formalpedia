-- Prove2me | solution 1 for GlobalTheory.MatchCoord.MeetsOpens.hom_ext_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:37:59.405064+00:00
-- url     : https://prove2.me/submissions/0b8cbbfd-551d-4b8b-9710-e49626a90660

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
namespace GlobalTheory.MatchCoord
namespace MeetsOpens
theorem _root_.solution [IsReduced X] [X'.IsSeparated] (hx : MeetsOpens x) (u : Y ⟶ X)
    [IsOpenImmersion u] {f g : Y ⟶ X'} (h : ∀ j (y : Sp F ⟶ Y), y ≫ u = x j → y ≫ f = y ≫ g) : f = g := by
  have : IsReduced Y := isReduced_of_isOpenImmersion u
  suffices IsDominant (equalizer.ι f g) from ext_of_isDominant (equalizer.ι f g) (equalizer.condition _ _)
  refine ⟨dense_iff_inter_open.2 ?_⟩
  rintro U hU ⟨y₀, hy₀⟩
  obtain ⟨j, hj⟩ := hx (u ''ᵁ ⟨U, hU⟩) (u y₀) ⟨y₀, hy₀, rfl⟩
  obtain ⟨y₁, hy₁, e⟩ := mem_of_le hj
  have hr : Set.range (x j) ⊆ Set.range u := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, -, hb⟩ := hj (Set.mem_univ a)
    exact ⟨b, hb⟩
  have e₁ := IsOpenImmersion.lift_fac u (x j) hr
  refine ⟨y₁, hy₁, equalizer.lift _ (h j _ e₁) (pt F), ?_⟩
  rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
  refine u.isOpenEmbedding.injective ?_
  rw [← Scheme.Hom.comp_apply, e₁]
  exact e.symm
end MeetsOpens
end GlobalTheory.MatchCoord
