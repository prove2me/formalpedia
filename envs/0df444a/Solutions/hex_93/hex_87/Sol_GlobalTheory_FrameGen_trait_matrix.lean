-- Prove2me | solution 1 for GlobalTheory.FrameGen.trait_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:09.443165+00:00
-- url     : https://prove2.me/submissions/f9fbf728-dc3e-4158-8eac-d243c6b6fb5c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_83.hex_1e.Thm_GlobalTheory_FrameGen_rel_one_of_lin
import Theorems.hex_11.hex_13.Thm_GlobalTheory_FrameGen_exists_rel
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_34.hex_86.Thm_GlobalTheory_FrameGen_hom_unique
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
variable {U : Z.Opens} {m n : ℕ} {b : Fin m → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))}
variable {R : Type} [CommRing R] [IsDomain R] {x : Sp (FractionRing R) ⟶ Z}
  {f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))}
namespace GlobalTheory.FrameGen
theorem _root_.solution (hL : L.IsLB) (hb : TraitBasis G L N U b) (hx : Set.range x ⊆ abLocus G) (hf : IsFrame G L N x f)
    {xU : Over.mk x ⟶ Over.mk U.ι} {M} (hM : Rel G L N xU b (𝟙 _) f M)
    {W : Type} [CommRing W] [IsDomain W] [IsLocalRing W] (hW : CDvr W) (φ : R →+* W)
    (gam : FractionRing R →+* FractionRing W) (hg : ∀ r, gam (algebraMap R _ r) = algebraMap W _ (φ r))
    {χ : Sp W ⟶ Z} (h : spMap gam ≫ x = jK W ≫ χ) (χU : Over.mk χ ⟶ Over.mk U.ι) :
    ∃ (M' : Matrix (Fin m) (Fin n) Γ(Sp W, ⊤)) (P' : Matrix (Fin n) (Fin m) Γ(Sp W, ⊤)), M' * P' = 1 ∧ P' * M' = 1 ∧
      Matrix.map M (spMap gam).appTop.hom = M'.map (jK W).appTop.hom := by
  obtain ⟨b', hb', hbb⟩ := hf W hW φ gam hg χ h
  have hr : Set.range (jK W ≫ χ) ⊆ abLocus G := by rw [← h]; rintro _ ⟨t, rfl⟩; exact hx ⟨_, rfl⟩
  have hU := hb.basis hW χU hr
  obtain ⟨M', hM'⟩ := exists_rel hL hb' χU b
  obtain ⟨P', hP'⟩ := exists_rel hL hU (𝟙 _) b'
  have e₁ : M' * P' = 1 := (hM'.trans hP').unique hL hU Rel.refl
  have e₂ : P' * M' = 1 := (hP'.trans hM').unique hL hb' Rel.refl
  refine ⟨M', P', e₁, e₂, ?_⟩
  haveI : CharZero W := hW.2.2
  have r₁ := hM.pull (Over.homMk (spMap gam) h : Over.mk (jK W ≫ χ) ⟶ Over.mk x)
  have r₂ := (rel_one_of_lin hL hbb).1
  have r₃ := hP'.pull (Over.homMk (jK W) rfl : Over.mk (jK W ≫ χ) ⟶ Over.mk χ)
  rw [Category.comp_id] at r₁ r₃
  have r₄ := (r₁.trans r₂).trans r₃
  rw [hom_unique (_ ≫ xU) ((Over.homMk (jK W) rfl : Over.mk (jK W ≫ χ) ⟶ Over.mk χ) ≫ χU), Matrix.mul_one] at r₄
  have e₃ : Matrix.map M (spMap gam).appTop.hom * P'.map (jK W).appTop.hom = 1 := hb.unique hL hr r₄ Rel.refl
  have e₄ : P'.map (jK W).appTop.hom * M'.map (jK W).appTop.hom = 1 := by
    rw [← Matrix.map_mul, e₂, Matrix.map_one _ (map_zero _) (map_one _)]
  exact (Matrix.mul_one _).symm.trans ((congrArg _ e₄.symm).trans ((Matrix.mul_assoc _ _ _).symm.trans
    ((congrArg (· * M'.map (jK W).appTop.hom) e₃).trans (Matrix.one_mul _))))
end GlobalTheory.FrameGen
