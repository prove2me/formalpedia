-- Prove2me | solution 1 for GlobalTheory.FamFieldPull.pull_fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:49.23056+00:00
-- url     : https://prove2.me/submissions/5a4bf5ed-5a65-4af9-b9ee-b2fb459a824e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Theorems.hex_e3.hex_76.Thm_P2M_GlobalTheory_FamFieldPull_fam__pr_1c2fe15d99d2
import Theorems.hex_f6.hex_1e.Thm_GlobalTheory_FamFieldPull_trF_pr
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_FamFieldPull_gen_pr
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_e6.hex_dd.Thm_GlobalTheory_BoxFamily_trF_pr
import Theorems.hex_ad.hex_10.Thm_GlobalTheory_BoxFamily_unit_shuffle
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FamFieldPull
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') (F : Type) [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hT : (TF (R := R') F).hom ≫ specOf φ = (TF (R := R) F).hom)
  {Θ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left}
  (h₁ : Θ ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R') F) D'.P.A).left)
  (h₂ : Θ ≫ (DegPre.prB D F).left = (DegPre.prB D' F).left ≫ prA hD)
include hT h₁ h₂
namespace GlobalTheory.FamFieldPull
theorem _root_.solution (hG : GlobalFnsSt) (k : ℕ) (s : Fam D F k)
    (s' : ∀ x : D'.X, LB.Sec (LB.LinComb D'.P.L (DegPre.famφ D' F x) (DegPre.famε k)))
    (hs : ∀ x, IsSecPull hD.w (DegPre.famφ D' F x) (DegPre.famφ D F (hD.xe x)) (DegPre.famε k) Θ (s' x)
      (s.s (hD.xe x))) : DegPre.FamFE D' F k s' := by
  intro mu α u' hu' hc'
  obtain ⟨u, hu, hc⟩ := (gen_fe (D := D) (F := F) hG k (hD.xe mu) (hD.xe α)).1
  refine (secRel_iff D'.P.isLB _ _ _ _ _ _ _ _ _ u').2 fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := BoxFamily.exists_good_at D.P.isLB y
  have e₁ := (hs (α + k • mu)).val (famφ_pr hD F hT h₁ h₂ _) (𝟙 _) y hJ hJ'
  have e₂ := (hs α).val (famφ_pr hD F hT h₁ h₂ _) (𝟙 _ ≫ (DegPre.trF D' F mu).left) y hJ hJ'
  have e₃ := gen_pr hD F hT h₁ h₂ hG k α mu u' hu' hc' u hu hc (𝟙 _) y hJ hJ'
  have e₄ : sval (s.s (hD.xe (α + k • mu))) (𝟙 _ ≫ Θ) y J =
      sval (s.s (hD.xe α)) ((𝟙 _ ≫ (DegPre.trF D' F mu).left) ≫ Θ) y J * (val u (𝟙 _ ≫ Θ) y J).val := by
    have := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).1 (s.fe _ _ u hu hc) _ (𝟙 _ ≫ Θ) y J hJ
    rw [map_add, map_nsmul, this, Category.assoc, Category.assoc, trF_pr hD F hT h₁ h₂]
  have e₅ : (∏ a, wGerm hD.w y J J' (𝟙 _ ≫ DegPre.deltaφ D' F k α mu a) ^ DegPre.deltaε k a) =
      (∏ a, wGerm hD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F (α + k • mu) a) ^ DegPre.famε k a) *
      (∏ a, wGerm hD.w y J J' ((𝟙 _ ≫ (DegPre.trF D' F mu).left) ≫ DegPre.famφ D' F α a) ^ DegPre.famε k a)⁻¹ := by
    simp only [Category.assoc]
    exact prod_sum₂ (K := Fin 4) (K' := Fin 4) _ rfl (prod_neg _ _ rfl)
  refine (∏ a, wGerm hD.w y J J' (𝟙 _ ≫ DegPre.famφ D' F (α + k • mu) a) ^ DegPre.famε k a).mul_right_inj.1 ?_
  refine e₁.symm.trans (e₄.trans ?_)
  rw [e₃, e₅]
  refine (congrArg₂ (· * ·) e₂ rfl).trans ?_
  exact BoxFamily.unit_shuffle _ _ _ _
end GlobalTheory.FamFieldPull
