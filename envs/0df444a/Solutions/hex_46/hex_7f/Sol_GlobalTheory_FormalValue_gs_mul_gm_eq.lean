-- Prove2me | solution 1 for GlobalTheory.FormalValue.gs_mul_gm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:23:06.940832+00:00
-- url     : https://prove2.me/submissions/53cdd7bf-0145-4049-9281-830a7e9d1cef

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_b2.hex_56.Thm_P2M_GlobalTheory_FormalValue_basePt_fam_B_bf351f5a3816
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
namespace GlobalTheory.FormalValue
theorem _root_.solution {α : D.toPre.X} {jM : D.toPre.P.L.ι} {jf jt : Fin 4 → D.toPre.P.L.ι}
    (hc : CohCharts g α jM jf jt) {k : ℕ} (t : D.toPre.SecB k α) {Z : Scheme.{0}} (r : Z ⟶ Sp S) {z : Z} {J}
    (hJ : Good D.toPre.P.L z J) (hM : J (r ≫ basePt g) = jM) :
    gs (r ≫ basePt g) z (LB.wchart D.toPre.P.L (D.toPre.famφB α) jf) (t.f jf) *
        (gm r z (LB.wchart D.toPre.P.L (coordφ g α) jt) ((coord g α).s jt)).val =
      sval t (r ≫ basePt g) z J * (val (coord g α) r z J).val := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  obtain ⟨b₀, b₁, b₂, b₃⟩ := basePt_famφB g α
  have f₀ : jf 0 = jM := h₃ (.inr (.inl 0)) (.inl PUnit.unit) b₀
  have f₁ : jf 1 = jt 0 := h₃ (.inr (.inl 1)) (.inr (.inr 0)) b₁
  have f₂ : jf 2 = jt 1 := h₃ (.inr (.inl 2)) (.inr (.inr 1)) b₂
  have f₃ : jf 3 = jt 3 := h₃ (.inr (.inl 3)) (.inr (.inr 3)) b₃
  have t₂ : jt 2 = jM := h₃ (.inr (.inr 2)) (.inl PUnit.unit) rfl
  have e₁ := sec_trans t (r ≫ basePt g) z (top_le_comp h₁ (𝟙 _) (show r z ∈ (⊤ : (Sp S).Opens) from trivial))
    (hJ.mem (D.toPre.famφB α) (r ≫ basePt g))
  have e₂ := gen_trans (t := coord g α) (g.isGen α) r z (h₂ (show r z ∈ (⊤ : (Sp S).Opens) from trivial))
    (hJ.mem (coordφ g α) r)
  refine (congrArg₂ (· * ·) e₁ (congrArg Units.val e₂)).trans ?_
  rw [Units.val_mul, _root_.mul_mul_mul_comm, ← Units.val_mul]
  refine (congrArg (· * _) (congrArg Units.val (?_ : _ = (1 : (Z.presheaf.stalk z)ˣ)))).trans (_root_.one_mul _)
  let h : (Z ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι → (Z.presheaf.stalk z)ˣ := fun ψ j =>
    gm ψ z (D.toPre.P.L.U j ⊓ D.toPre.P.L.U (J ψ)) (D.toPre.P.L.g j (J ψ))
  have h₀ : h (r ≫ basePt g) jM = 1 := by
    subst hM
    exact gm_self D.toPre.P.isLB _ z (hJ _)
  show (∏ a, h ((r ≫ basePt g) ≫ D.toPre.famφB α a) (jf a) ^ DegPre.famε k a) *
    ∏ a, h (r ≫ coordφ g α a) (jt a) ^ DegPre.gtε a = 1
  simp only [Category.assoc, Fin.prod_univ_four]
  rw [b₀, b₁, b₂, b₃, f₀, f₁, f₂, f₃, t₂, show coordφ g α 2 = basePt g from rfl, h₀]
  show 1 ^ ((k : ℤ) - 1) * _ ^ (1 : ℤ) * _ ^ (-1 : ℤ) * _ ^ (1 : ℤ) *
    (_ ^ (-1 : ℤ) * _ ^ (1 : ℤ) * 1 ^ (1 : ℤ) * _ ^ (-1 : ℤ)) = _
  simp only [one_zpow, zpow_neg, zpow_one]
  generalize h _ (jt 0) = a
  generalize h _ (jt 1) = b
  generalize h _ (jt 3) = c
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel
end GlobalTheory.FormalValue
