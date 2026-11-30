-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.psiUnitOn_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:58.234338+00:00
-- url     : https://prove2.me/submissions/22c745e4-58eb-493e-bb2f-0e16a4e935f1

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_36.hex_02.Thm_GlobalTheory_UnramTorsion_exists_unit_near
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.UnramTorsion
theorem _root_.solution (χ : D.X) (P : PrimeSpectrum R) (j₀ : D.P.L.ι) (hj : (D.c χ).left P ∈ D.P.L.U j₀) (r s : R)
    (hr : r ∉ P.asIdeal) (hs : s ∉ P.asIdeal)
    (h : (psiLoc D χ j₀ : FractionRing R) * algebraMap R _ s = algebraMap R _ r) :
    ∃ V : (Sp R).Opens, P ∈ V ∧ PsiUnitOn D χ V := by
  obtain ⟨V₁, u₁, p₁, e₁⟩ := exists_unit_near (algebraMap R (FractionRing R)) P r hr
  obtain ⟨V₂, u₂, p₂, e₂⟩ := exists_unit_near (algebraMap R (FractionRing R)) P s hs
  have key : ∀ y : (TK R).left, jK R y ∈ V₁ → jK R y ∈ V₂ → gm (jK R) y V₁ u₁ * (gm (jK R) y V₂ u₂)⁻¹ =
      gm (𝟙 (TK R).left) y (LB.wchart D.P.L (fun _ : PUnit => D.xK χ) fun _ => j₀) ((D.psi χ).s fun _ => j₀) := by
    intro y h₁ h₂
    obtain rfl : y = closedPoint (FractionRing R) := Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) _ _
    refine mul_inv_eq_iff_eq_mul.2 (Units.map_injective
      (f := (stalkClosedPointIso (CommRingCat.of (FractionRing R))).hom.hom.toMonoidHom)
      (stalkClosedPointIso (CommRingCat.of (FractionRing R))).commRingCatIsoToRingEquiv.injective ?_)
    refine Eq.trans ?_ (map_mul (sig (FractionRing R)) _ _).symm
    exact Units.ext ((e₁ h₁).trans (h.symm.trans (congrArg ((psiLoc D χ j₀ : FractionRing R) * ·) (e₂ h₂).symm)))
  refine ⟨V₁ ⊓ V₂ ⊓ (D.c χ).left ⁻¹ᵁ D.P.L.U j₀, ⟨⟨p₁, p₂⟩, hj⟩, fun j V _ hV hle hh => ?_⟩
  have l₁ : V ≤ V₁ := fun x hx => (hV hx).1.1
  have l₂ : V ≤ V₂ := fun x hx => (hV hx).1.2
  have l₃ : V ≤ (show Sp R ⟶ D.P.A.left from (D.c χ).left) ⁻¹ᵁ (D.P.L.U (j PUnit.unit) ⊓ D.P.L.U j₀) :=
    fun x hx => ⟨hle hx, (hV hx).2⟩
  obtain ⟨u, hu⟩ : ∃ u : Γ(Sp R, V)ˣ, ∀ y : (TK R).left, jK R y ∈ V → gm (jK R) y V u =
      (gm (jK R ≫ (show Sp R ⟶ D.P.A.left from (D.c χ).left)) y _ (D.P.L.g (j PUnit.unit) j₀))⁻¹ * (gm (jK R) y V₁ u₁ * (gm (jK R) y V₂ u₂)⁻¹) := by
    refine ⟨(res l₃ (pullU (show Sp R ⟶ D.P.A.left from (D.c χ).left) _ (D.P.L.g (j PUnit.unit) j₀)))⁻¹ *
      (res l₁ u₁ * (res l₂ u₂)⁻¹), fun y hy => ?_⟩
    have a₁ := gm_res (jK R) y l₁ hy u₁
    have a₂ := gm_res (jK R) y l₂ hy u₂
    have a₃ := (gm_res (jK R) y l₃ hy _).trans (gm_pull (jK R) (show Sp R ⟶ D.P.A.left from (D.c χ).left) y _ (l₃ hy)
      (D.P.L.g (j PUnit.unit) j₀))
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_inv _ _).trans (congrArg (·⁻¹) a₃))
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) a₁ ((map_inv _ _).trans (congrArg (·⁻¹) a₂)))))
  refine ⟨u.val, u.isUnit, ?_⟩
  have : pullU (jK R) V u = res hh ((D.psi χ).s j) := unit_ext fun y hy => by
    have p := gm_pull (𝟙 _) (jK R) y V hy u
    rw [Category.id_comp] at p
    refine p.trans (Eq.trans ?_ (gm_res _ y hh hy _).symm)
    have m₀ : (𝟙 (TK R).left : _ ⟶ _) y ∈
        LB.wchart D.P.L (fun _ : PUnit => D.xK χ) fun _ => j₀ := Set.mem_iInter.2 fun _ => (l₃ hy).2
    refine Eq.trans ?_ (gen_trans (D.psi_gen χ) (𝟙 _) y (hh hy) m₀).symm
    refine (hu y hy).trans (congrArg₂ (· * ·) ?_ (key y (l₁ hy) (l₂ hy)))
    simp only [trF, Category.id_comp, Fintype.prod_unique, zpow_neg_one]
    rfl
  exact congrArg Units.val this
end GlobalTheory.UnramTorsion
