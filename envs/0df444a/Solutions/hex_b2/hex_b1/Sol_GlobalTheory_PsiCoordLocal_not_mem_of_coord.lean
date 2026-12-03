-- Prove2me | solution 1 for GlobalTheory.PsiCoordLocal.not_mem_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:23:45.255587+00:00
-- url     : https://prove2.me/submissions/3e9985b7-6311-4c70-bc6d-e7b00c848c78

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Theorems.hex_44.hex_aa.Thm_GlobalTheory_PsiCoordLocal_jK_app_inj
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_PsiCoordLocal_generic_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
variable (D : DegPre R) (χ : D.X)
variable {D χ}
namespace GlobalTheory.PsiCoordLocal
theorem _root_.solution {W : Set (Sp R)} {𝔭 : PrimeSpectrum R} (hW : IsOpen W) (hp : 𝔭 ∈ W) (hU : PsiUnitOn D χ W)
    {r : R} (h : PsiCoord D χ r) : r ∉ 𝔭.asIdeal := by
  obtain ⟨j, hj, h, e⟩ := h
  obtain ⟨V, hV, hpV, hle⟩ := exists_isAffineOpen_mem_and_subset (X := Spec (CommRingCat.of R)) (x := 𝔭)
    (U := ⟨W, hW⟩) hp
  have h₂ : V ≤ (D.c χ).left ⁻¹ᵁ D.P.L.U (j PUnit.unit) := le_top.trans hj
  obtain ⟨s, hs, es⟩ := hU j V hV hle h₂ (generic_le D χ j h₂)
  have k : DegPre.toOpen (R := R) V r = s := by
    refine jK_app_inj V (Eq.trans ?_ es.symm)
    refine fn_ext fun y hy => ?_
    have hy' : jK R y ∈ V := hy
    have a := congrArg (gs (𝟙 _) y _) e
    have a₁ := gs_pull (𝟙 _) (jK R) y ⊤ trivial (DegPre.toOpen (R := R) ⊤ r)
    have a₂ := gs_res (𝟙 _) y h trivial ((D.psi χ).s j).val
    refine (gs_pull (𝟙 _) (jK R) y V hy' _).trans (Eq.trans ?_ (gs_res (𝟙 _) y (generic_le D χ j h₂) hy _).symm)
    refine Eq.trans ?_ (a₁.symm.trans (a.trans a₂))
    rw [Category.id_comp]
    exact (gs_res (jK R) y le_top hy' _).trans (gs_res (jK R) y (le_top : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ ⊤) trivial _).symm
  rw [← k] at hs
  have b := (Spec (CommRingCat.of R)).basicOpen_of_isUnit hs
  have c : (Spec (CommRingCat.of R)).basicOpen (DegPre.toOpen (R := R) V r) =
      V ⊓ (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) :=
    (Spec (CommRingCat.of R)).basicOpen_res _ _
  rw [b, basicOpen_eq_of_affine] at c
  exact (c.le hpV).2
end GlobalTheory.PsiCoordLocal
