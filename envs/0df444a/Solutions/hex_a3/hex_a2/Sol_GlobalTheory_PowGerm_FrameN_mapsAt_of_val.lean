-- Prove2me | solution 1 for GlobalTheory.PowGerm.FrameN.mapsAt_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:20.420491+00:00
-- url     : https://prove2.me/submissions/0f0d195c-2177-43f3-9cb1-ac41dab92117

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_37.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFramesEL
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7f.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_isGen
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.FrameN
open GlobalTheory.BoxFamily
variable {X X' Y Y₀ Y₁ Y₂ Z : Scheme.{0}} {M : LB X} {M' : LB X'} {n : ℕ} {pr : Fin n → (X' ⟶ X)}
namespace GlobalTheory.PowGerm.FrameN
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) (hw : w.IsGen)
    (p : Y ⟶ X') (q : ℤ) (a : LB.Gen (LB.LinComb M' (K := PUnit) (fun _ => p) (fun _ => q)))
    (b : LB.Gen (LB.LinComb M (K := Fin n) (fun i => p ≫ pr i) (fun _ => q))) (hb : b.IsGen)
    (H : ∀ y J J', Good M y J → Good M' y J' → val b (𝟙 Y) y J = om w y J J' (𝟙 Y ≫ p) ^ q * val a (𝟙 Y) y J') :
    GeneratorPullback.MapsAt M M' pr w p q a b := by
  intro jN jL
  refine unit_ext fun y hy => ?_
  obtain ⟨J, hJ⟩ := exists_good_at hM y
  obtain ⟨J', hJ', e⟩ := exists_good M' hM' y (fun _ : PUnit => 𝟙 Y ≫ p) (fun _ => jL) (fun _ _ _ => rfl) (fun _ => hy.2)
  have e' : J' (𝟙 Y ≫ p) = jL := e PUnit.unit
  have h := H y J J' hJ hJ'
  rw [val_of a _ y J' (fun _ => jL) (fun _ => e'),
    val_of b _ y J (fun i => J ((𝟙 Y ≫ p) ≫ pr i)) (fun i => by rw [Category.assoc]), om, e'] at h
  have m₁ : (𝟙 Y : Y ⟶ Y) y ∈ LB.wchart M (fun i => p ≫ pr i) jN := GeneratorPullback.mapsAt_le_b M M' pr p jN jL hy
  have m₂ : (𝟙 Y : Y ⟶ Y) y ∈ LB.wchart M (fun i => p ≫ pr i) (fun i => J ((𝟙 Y ≫ p) ≫ pr i)) :=
    Set.mem_iInter.2 fun i => hJ ((𝟙 Y ≫ p) ≫ pr i)
  have m₃ : (𝟙 Y ≫ p) y ∈ LB.wchart M pr jN := hy.1
  have m₄ : (𝟙 Y ≫ p) y ∈ LB.wchart M pr (fun i => J ((𝟙 Y ≫ p) ≫ pr i)) :=
    Set.mem_iInter.2 fun i => hJ ((𝟙 Y ≫ p) ≫ pr i)
  have m₅ : (𝟙 Y ≫ p) y ∈ M'.U jL := hy.2
  have g := gm_isGen hw (𝟙 Y ≫ p) y jN (fun i => J ((𝟙 Y ≫ p) ≫ pr i)) jL jL m₃ m₄ m₅ m₅
  rw [gm_self hM' _ y m₅, inv_one, _root_.mul_one] at g
  have g' := g.trans (congrArg₂ (· * ·) (gm_linComb M pr (fun _ => 1) (𝟙 Y ≫ p) y _ _ m₃ m₄) rfl)
  refine ((gm_res _ y _ hy _).trans (gen_trans hb _ y m₁ m₂)).trans (Eq.trans ?_ ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) ((map_zpow _ _ _).trans (congrArg (· ^ q) ((gm_pull (𝟙 Y) p y _ hy _).trans g')))
      (gm_res _ y _ hy _))).symm)
  rw [h, mul_zpow, ← _root_.mul_assoc, ← Finset.prod_zpow]
  simp only [trF, zpow_one, Category.assoc]
  rfl
end GlobalTheory.PowGerm.FrameN
