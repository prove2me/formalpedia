-- Prove2me | solution 1 for GlobalTheory.PowGerm.FrameN.core_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:25:01.344862+00:00
-- url     : https://prove2.me/submissions/56f2de57-1734-4e21-a591-e1bdd7bb9314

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
import Theorems.hex_ac.hex_cf.Thm_GlobalTheory_PowGerm_FrameN_finProd_isGen
import Theorems.hex_a3.hex_a2.Thm_GlobalTheory_PowGerm_FrameN_mapsAt_of_val
import Theorems.hex_3b.hex_40.Thm_GlobalTheory_PowGerm_FrameN_clause_iff
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_74.hex_e8.Thm_GlobalTheory_BoxFamily_mapsAt_val
import Theorems.hex_57.hex_26.Thm_GlobalTheory_BoxFamily_val_finProd
import Theorems.hex_7d.hex_d7.Thm_GlobalTheory_BoxFamily_val_powGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
    {x : Y₀ ⟶ X} (τ₁ : LB.Gen (LB.LinComb M (K := Fin 1) (fun _ => x) (fun _ => 1))) (h₁ : τ₁.IsGen)
    (cp : Fin n → (Y₂ ⟶ Y₀)) {zv : Y₂ ⟶ X'} (hz : ∀ i, zv ≫ pr i = cp i ≫ x)
    (τ₂ : LB.Gen (LB.LinComb M' (K := Fin 1) (fun _ => zv) (fun _ => 1))) (h₂ : τ₂.IsGen)
    (hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (y : Z) (J J'), Good M y J → Good M' y J' →
      om w y J J' (r ≫ zv) * val τ₂ r y J' = ∏ i, val τ₁ (r ≫ cp i) y J)
    (s : Y ⟶ Y₂) (g : Y₁ ⟶ X') (z : Y ⟶ Y₁) (hzg : z ≫ g = s ≫ zv) (q : ℕ)
    {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ} (c : LB.Gen (LB.LinComb M φ ε))
    (hc : ∀ y J, Good M y J → val c (𝟙 Y) y J = ∏ i, val τ₁ (s ≫ cp i) y J ^ q)
    (σ : LB.Sec (LB.LinComb M' (K := Fin 1) (fun _ => g) (fun _ => (q : ℤ)))) (a : Γ(Y, ⊤)) :
    (∃ (τ : LB.Gen (LB.LinComb M' (K := PUnit.{1}) (fun _ => z ≫ g) (fun _ => (q : ℤ))))
      (b : LB.Gen (LB.LinComb M (K := Fin n) (fun i => (z ≫ g) ≫ pr i) (fun _ => (q : ℤ)))),
      GeneratorPullback.MapsAt M M' pr w (z ≫ g) q τ b ∧ LB.Gen.Corr M _ _ _ _ b c ∧
      ∀ j : Fin 1 → M'.ι, (Y.presheaf.map (homOfLE (ExpBijectiveUniformisation.wchart_comp_le M' g z j)).op).hom ((z.app _).hom (σ.f j)) =
        (Y.presheaf.map (homOfLE le_top).op).hom a * (τ.s (fun _ => j 0)).val) ↔
    ∀ y J, Good M' y J → sval σ z y J = gs (𝟙 Y) y ⊤ a * (val τ₂ s y J ^ q).val := by
  have hp : ∀ y J J', Good M y J → Good M' y J' → ∏ i, val τ₁ (s ≫ cp i) y J ^ q =
      om w y J J' (𝟙 Y ≫ z ≫ g) ^ (q : ℤ) * val τ₂ s y J' ^ q := fun y J J' hJ hJ' => by
    rw [Finset.prod_pow, ← hv _ s y J J' hJ hJ', Category.id_comp, hzg, zpow_natCast, mul_pow]
  constructor
  · rintro ⟨τ, b, m, cr, cl⟩ y J' hJ'
    obtain ⟨J, hJ⟩ := exists_good_at hM y
    have e := (mapsAt_val w _ _ τ b m (𝟙 Y) y hJ hJ').symm.trans ((val_corr hJ cr (𝟙 Y)).trans
      ((hc y J hJ).trans (hp y J J' hJ hJ')))
    rw [(clause_iff hM' g z q σ a τ).1 cl y J' hJ', mul_left_cancel e]
  · intro H
    obtain ⟨τ, -, hτ⟩ := exists_gen hM' (K' := PUnit.{1}) (φ' := fun _ => z ≫ g) (ε' := fun _ => (q : ℤ)) (by
        intro U _ h
        simp [hzg]) _
      (DVR.powGen_isGen M' _ _ _ (DVR.pullGen_isGen M' _ _ _ h₂ s) q)
    obtain ⟨b, hb, hbv⟩ := exists_gen hM (K' := Fin n) (φ' := fun i => (z ≫ g) ≫ pr i) (ε' := fun _ => (q : ℤ)) (by
        intro U _ h
        simp [hzg, hz, Fintype.prod_prod_type]) _
      (finProd_isGen (I := Fin n) _ _ _ fun i =>
        DVR.powGen_isGen M _ _ _ (DVR.pullGen_isGen M _ _ _ h₁ (s ≫ cp i)) q)
    have τv : ∀ y J', Good M' y J' → val τ (𝟙 Y) y J' = val τ₂ s y J' ^ q := fun y J' hJ' => by
      rw [hτ _ _ y J' hJ', val_powGen, val_pull hJ', Category.id_comp]
    have bv : ∀ y J, Good M y J → val b (𝟙 Y) y J = ∏ i, val τ₁ (s ≫ cp i) y J ^ q := fun y J hJ => by
      rw [hbv _ _ y J hJ, val_finProd _ _ _ _ _ hJ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [val_powGen, val_pull hJ, Category.id_comp]
    refine ⟨τ, b, mapsAt_of_val hM hM' w hw _ _ τ b hb fun y J J' hJ hJ' => ?_,
      corr_of_val hM fun y J hJ => (bv y J hJ).trans (hc y J hJ).symm,
      (clause_iff hM' g z q σ a τ).2 fun y J' hJ' => ?_⟩
    · rw [bv y J hJ, τv y J' hJ', hp y J J' hJ hJ']
    · rw [τv y J' hJ', H y J' hJ']
end GlobalTheory.PowGerm.FrameN
