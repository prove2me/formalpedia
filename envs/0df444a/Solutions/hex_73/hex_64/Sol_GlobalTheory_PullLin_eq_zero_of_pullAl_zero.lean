-- Prove2me | solution 1 for GlobalTheory.PullLin.eq_zero_of_pullAl_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:46.018441+00:00
-- url     : https://prove2.me/submissions/e1d700a6-8785-4973-b09f-76c007b4ff16

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_5e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEInst
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Theorems.hex_2b.hex_26.Thm_GlobalTheory_PullLin_sec_eq_zero_of_flat
import Theorems.hex_70.hex_e6.Thm_GlobalTheory_PullLin_isPullback_aF
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_PullLin_aF_mul
import Theorems.hex_f4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_DVR_act_nsmul
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff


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
open GlobalTheory GlobalTheory.PullLin
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace GlobalTheory.PullLin
theorem _root_.solution (hM : MulNSt) (oa : D.toPre.OAct O) (a : O) (k N : ℕ) (hN : 1 ≤ N)
    (haa : a * star a = (N : O)) {s : Fam D.toPre F k} (h : PullAl D F oa a k N s 0) : s = 0 := by
  obtain ⟨-, hflat, hsurj, -⟩ := hM _ D.toPre.P N hN
  have hm : oa.onB.act (a * star a) = mulA D.toPre.P.A N := by
    rw [haa, ← _root_.mul_one (N : O), act_nsmul, oa.onB.map_one]
  rw [← hm] at hflat hsurj
  have hp := isPullback_aF (F := F) oa (a * star a)
  have : Flat (aF D F oa (a * star a)).left := MorphismProperty.of_isPullback hp.flip hflat
  have : Surjective (aF D F oa (a * star a)).left := MorphismProperty.of_isPullback hp.flip hsurj
  refine fam_ext fun χ j => sec_eq_zero_of_flat D.toPre.P.isLB (s.s χ) (aF D F oa (a * star a)).left
    (fun x J hJ => ?_) j
  obtain ⟨u, -, -, e⟩ := h.1 χ
  have e₁ := (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ u).1 e _ (aF D F oa (star a)).left x J hJ
  have e₀ : sval ((0 : Fam D.toPre F (k * N)).s (star a • χ)) (aF D F oa (star a)).left x J = 0 :=
    gs_zero _ x _ (hJ.mem _ _)
  rw [e₀, ← Over.comp_left, ← aF_mul] at e₁
  exact (Units.mul_left_eq_zero _).1 e₁.symm
end GlobalTheory.PullLin
