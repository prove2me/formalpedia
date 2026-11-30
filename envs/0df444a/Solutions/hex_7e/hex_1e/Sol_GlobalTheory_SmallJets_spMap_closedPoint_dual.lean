-- Prove2me | solution 1 for GlobalTheory.SmallJets.spMap_closedPoint_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:14:08.143538+00:00
-- url     : https://prove2.me/submissions/a96b5485-df36-42d7-b6ef-2098028d4198

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Theorems.hex_31.hex_1b.Thm_GlobalTheory_SmallJets_isUnit_of_aug
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_d4.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_elt_nil
import Theorems.hex_48.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isUnit_of_aug
import Theorems.hex_7e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_f2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_nil
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_c2.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Chart_zR_mem_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
open Chart ChartBaseChange
open scoped CategoryTheory.Obj
namespace GlobalTheory.SmallJets
theorem _root_.solution {k : Type} [CommRing k] (hk : IsField k) {d n : ℕ} [IsLocalRing (JetR k (Fin d) n)]
    [IsLocalRing (DualNumber k)] (φ : JetR k (Fin d) n →ₐ[k] DualNumber k) :
    Geo.Tor.spMap φ.toRingHom (closedPoint _) = closedPoint _ := by
  have ha : (TrivSqZeroExt.fstHom k k k).comp φ = jetAug k (Fin d) n := jet_ext fun l => by
    letI := hk.toField
    rw [jetAug_zR]
    exact ((elt_nil _ (ker_jetAug_nil (R := k) (Fin d) n) _ (zR_mem_ker n l)).map _).eq_zero
  have : IsLocalHom φ.toRingHom := ⟨fun s hs => isUnit_of_aug _ (ker_jetAug_pow _ _)
    (ha ▸ hs.map (TrivSqZeroExt.fstHom k k k))⟩
  exact IsLocalRing.comap_closedPoint φ.toRingHom
end GlobalTheory.SmallJets
