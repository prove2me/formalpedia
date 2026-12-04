-- Prove2me | solution 1 for GlobalTheory.ThetaDescent.exists_theta_pulled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:56.213159+00:00
-- url     : https://prove2.me/submissions/967f7354-a155-47bb-a403-4ab219975f6e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Theorems.hex_93.hex_ed.Thm_GlobalTheory_ThetaDescent_inv_cmp
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_ThetaDescent_moved_val
import Theorems.hex_bb.hex_9a.Thm_GlobalTheory_FamFieldPull_exists_genPull
import Theorems.hex_1b.hex_71.Thm_GlobalTheory_ThetaBaseChange_actVal_of_isActOf
import Theorems.hex_bc.hex_0a.Thm_GlobalTheory_ThetaBaseChange_translPt_cmp
import Theorems.hex_db.hex_e7.Thm_GlobalTheory_ThetaBaseChange_translT_cmp
import Theorems.hex_2e.hex_cc.Thm_GlobalTheory_ThetaScalar_ActVal_isActOf
import Theorems.hex_6b.hex_df.Thm_GlobalTheory_ThetaScalar_translT_snd_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaDescent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar GlobalTheory.ThetaBaseChange
  GlobalTheory.FamFieldPull
variable {S S' W : Scheme.{0}} {g : S' ⟶ S} {t : W ⟶ S} {t' : W ⟶ S'}
variable {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {Φ : A'.left ⟶ A.left} {L : LB A.left} {L' : LB A'.left}
namespace GlobalTheory.ThetaDescent
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (ht : t' ≫ g = t) (hp : IsGrpPullback A' A g Φ)
    {v : LB.Iso L' (L.pull Φ)} (hv : PGen v) {ω : (Over.mk t ⊗ A).left ⟶ (Over.mk t' ⊗ A').left}
    {Ω : (Over.mk t' ⊗ A').left ⟶ (Over.mk t ⊗ A).left}
    (h₁ : ω ≫ (fst (Over.mk t') A').left = (fst (Over.mk t) A).left)
    (h₂ : ω ≫ (snd (Over.mk t') A').left ≫ Φ = (snd (Over.mk t) A).left)
    (H₁ : Ω ≫ (fst (Over.mk t) A).left = (fst (Over.mk t') A').left)
    (H₂ : Ω ≫ (snd (Over.mk t) A).left = (snd (Over.mk t') A').left ≫ Φ) (hΩ : Ω ≫ ω = 𝟙 _) {k : ℤ}
    (θ : ThetaGrp A L k (Over.mk t)) {x' : Over.mk t' ⟶ A'} (hx : x'.left ≫ Φ = θ.pt.left) :
    ∃ θ' : ThetaGrp A' L' k (Over.mk t'), θ'.pt = x' ∧ ∀ s' s₂' s s₂, Moved v ω s' s → Moved v ω s₂' s₂ →
      IsActOf A L k θ s s₂ → IsActOf A' L' k θ' s' s₂' := by
  have c₁ := translPt_cmp ht hp hx h₁ h₂
  have c₂ := translT_cmp ht hp hx h₁ h₂
  have hω := inv_cmp h₁ h₂ H₁ H₂
  have c₃ : (translPt A' x').left ≫ Φ = Ω ≫ (translPt A θ.pt).left := by
    rw [← c₁, ← Category.assoc Ω, hΩ, Category.id_comp]
  have c₄ : (translT A' x').left ≫ Ω = Ω ≫ (translT A θ.pt).left := by
    have e := congrArg (fun q => Ω ≫ q ≫ Ω) c₂
    simp only [Category.assoc, hω, Category.comp_id] at e
    rw [e, ← Category.assoc Ω, hΩ, Category.id_comp]
  obtain ⟨u, hu, hval⟩ := exists_genPull v ((isGen_iff v).2 hv) hL hL' (K := Fin 2)
    ![(snd (Over.mk t') A').left, (translPt A' x').left]
    ![(snd (Over.mk t) A).left, (translPt A θ.pt).left] ![k, -k] Ω
    (fun κ => by fin_cases κ; exacts [H₂.symm, c₃]) θ.φ θ.isGen
  refine ⟨⟨x', u, hu⟩, rfl, fun s' s₂' s s₂ m m₂ H => ActVal.isActOf hL' fun Z r z J' hJ' => ?_⟩
  choose J hJ using fun ψ : Z ⟶ A.left => exists_chart hL (ψ z)
  have hJ : Good L z J := hJ
  have a := actVal_of_isActOf H Z (r ≫ Ω) z J hJ
  have b := hval Z r z J J' hJ hJ'
  have c := moved_val hΩ H₂ m₂ r z hJ hJ'
  have d := moved_val hΩ H₂ m (r ≫ (translT A' x').left) z hJ hJ'
  rw [Category.assoc, c₄, ← Category.assoc, Category.assoc r (translT A' x').left, translT_snd_left] at d
  rw [Fin.prod_univ_two] at b
  have f := c.symm.trans (a.trans (congrArg₂ (· * ·) (congrArg Units.val b) d))
  refine (Units.mul_right_inj (wGerm v z J J' (r ≫ (snd (Over.mk t') A').left) ^ k)).1 (f.trans ?_)
  show (wGerm v z J J' (r ≫ (snd (Over.mk t') A').left) ^ k * wGerm v z J J' (r ≫ (translPt A' x').left) ^ (-k) *
    thetaVal ⟨x', u, hu⟩ r z J').val * _ = _
  rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul, zpow_neg, mul_right_comm _ _⁻¹,
    inv_mul_cancel_right]
end GlobalTheory.ThetaDescent
