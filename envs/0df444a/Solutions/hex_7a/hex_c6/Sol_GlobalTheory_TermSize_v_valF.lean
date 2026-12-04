-- Prove2me | solution 1 for GlobalTheory.TermSize.v_valF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:12:52.917839+00:00
-- url     : https://prove2.me/submissions/5477924f-2b34-4bdf-b1d4-0155631f69b5

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_33.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMul
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_0d.hex_f5.Thm_GlobalTheory_UT_CoefBasic_cstH_inj
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_39.hex_6e.Thm_GlobalTheory_UT_CoefBasic_exists_pt
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_40.hex_2a.Thm_P2M_GlobalTheory_UT_CoefVal___inj_83bbc61b7480
import Theorems.hex_8f.hex_04.Thm_P2M_GlobalTheory_UT_CoefVal_gs___4fab1fcea1d3
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.TermSize
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT GlobalTheory.UT.CoefBasic IsLocalRing
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
namespace GlobalTheory.TermSize
theorem _root_.solution {ϖ : u.V} (hϖ : Irreducible ϖ) {v : AddValuation (PadicAlgCl p) (WithTop ℚ)}
    (hv : ValOver ϖ (PadicAlgCl p) v) (hO : ∀ x, 0 ≤ v x ↔ ‖x‖ ≤ 1) {g : GtPtF u.D.toPre (PadicAlgCl p)}
    {χ : u.D.toPre.X} {r : ℚ} (h : GenV hϖ hv (g.s χ) r) {J} (hJ : u.IntGood J) (hG : ∀ z, Good u.D.toPre.P.L z J) :
    v (valF (𝟙 (Sp (PadicAlgCl p))) _
      ((g.s χ).s (fun k => J (DegPre.gtφ u.D.toPre (PadicAlgCl p) g.b χ k))).val) = r := by
  obtain ⟨φ₀, h₀, t₀, ht₀, x, hx, e⟩ := h
  let e₁ : TWO.Ov v →+* OO p := (TWO.Ov v).subtype.codRestrict (OO p) fun x => (mem_OO_iff _).2 ((hO _).1 x.2)
  let e₂ : OO p →+* TWO.Ov v := (OO p).subtype.codRestrict (TWO.Ov v) fun x => (hO _).2 ((mem_OO_iff _).1 x.2)
  have c₁ : spMap e₂ ≫ spMap e₁ = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]; rfl
  have c₂ : gPt p ≫ spMap e₁ = (TWM.ιS hϖ hv).left := by
    rw [← Spec.map_comp]; rfl
  have c₃ : spMap e₁ ≫ (TWM.TO hϖ hv).hom = spMap u.j := (Spec.map_comp _ _).symm.trans rfl
  have c₄ : ∀ i, φ₀ i ≫ u.D.toPre.P.A.hom = (TWM.TO hϖ hv).hom := fun i =>
    CoefVal.ι_inj hϖ hv (X := Sp u.V) (by
      show _ ≫ _ ≫ _ = _ ≫ _
      rw [← Category.assoc, ← h₀ i, Over.w]
      fin_cases i <;> exact Over.w _)
  have le : (⊤ : (TWM.TO hϖ hv).left.Opens) ≤
      LB.wchart u.D.toPre.P.L φ₀ fun i => J ((TWM.ιS hϖ hv).left ≫ φ₀ i) := fun y _ => Set.mem_iInter.2 fun i => by
    have a := hJ (spMap e₁ ≫ φ₀ i) (by rw [Category.assoc, c₄, c₃]) (show spMap e₂ y ∈ ⊤ from trivial)
    rw [← Category.assoc, c₂] at a
    have b : (spMap e₁ ≫ φ₀ i) (spMap e₂ y) = φ₀ i y := by
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, c₁, Category.id_comp]
    have a' : (spMap e₁ ≫ φ₀ i) (spMap e₂ y) ∈ u.D.toPre.P.L.U (J ((TWM.ιS hϖ hv).left ≫ φ₀ i)) := a
    rw [b] at a'
    exact a'
  obtain ⟨z⟩ := exists_pt (R := u.V) (F := PadicAlgCl p)
  let a : Γ(Spec (CommRingCat.of (TWO.Ov v)), ⊤)ˣ := res le (t₀.s fun i => J ((TWM.ιS hϖ hv).left ≫ φ₀ i))
  have ha : v (TWM.ιr (v := v) a.val) = 0 :=
    TWO.v_unit v (Units.map (Scheme.ΓSpecIso (CommRingCat.of (TWO.Ov v))).hom.hom.toMonoidHom a)
  have e' := e z J (hG z)
  have e₃ : (val t₀ (TWM.ιS hϖ hv).left z J).val = UT.cst (R := u.V) (PadicAlgCl p) z (TWM.ιr (v := v) a.val) := by
    rw [← CoefVal.gs_ι hϖ hv]
    exact ((gs_unit _ z ⊤ trivial a).trans (congrArg Units.val (gm_res _ z le trivial _))).symm
  rw [e₃, val_of (g.s χ) _ z J (fun k => J (DegPre.gtφ u.D.toPre (PadicAlgCl p) g.b χ k))
    (fun k => by rw [Category.id_comp]), cst_eq, cst_eq, ← map_mul] at e'
  have e₄ := (toStk_valF (𝟙 (Sp (PadicAlgCl p))) _ z (Set.mem_iInter.2 fun k =>
    hG z (DegPre.gtφ u.D.toPre (PadicAlgCl p) g.b χ k)) _).trans e'
  have e₅ := cstH_inj (R := u.V) z e₄
  refine (congrArg v e₅).trans ?_
  rw [AddValuation.map_mul, hx, ha, add_zero]
end GlobalTheory.TermSize
