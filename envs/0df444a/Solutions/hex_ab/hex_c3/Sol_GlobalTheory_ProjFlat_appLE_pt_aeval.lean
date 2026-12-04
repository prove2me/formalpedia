-- Prove2me | solution 1 for GlobalTheory.ProjFlat.appLE_pt_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:01:40.383577+00:00
-- url     : https://prove2.me/submissions/a8080e2e-8c24-4b34-be46-a09327b30a46

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_5e.hex_5a.Thm_GlobalTheory_ProjFlat_baseRingHom_spMap
import Theorems.hex_57.hex_86.Thm_P2M_ReciprocityTheory_AnForm_R_eval__mul_const_of_isHomogeneous_b3d59a203a6a
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjFlat
theorem _root_.solution (c : R →+* A) (v : Fin (n + 1) → A) (hv : Ideal.span (Set.range v) = ⊤) (i : Fin (n + 1))
    {W : (Sp A).Opens} (h : W ≤ pt c v hv ⁻¹ᵁ chart R n i) {t : ℕ} {G : MvPolynomial (Fin (n + 1)) R}
    (hG : G.IsHomogeneous t) :
    ((pt c v hv).appLE _ W h).hom (aeval (ratio R n i) G) * fnOn W (v i) ^ t = fnOn W (eval₂ c v G) := by
  have e := congrArg (fun θ => θ G) (appLE_comp_aeval_ratio (φ := pt c v hv) (hi := h))
  rw [pt_str, baseRingHom_spMap] at e
  refine (congrArg (· * _) e).trans ?_
  rw [eval₂_comp_left, coe_eval₂Hom, ← ReciprocityTheory.AnForm.R.eval₂_mul_const_of_isHomogeneous _ _ _ hG]
  exact congrArg (eval₂ _ · G) (funext fun j => pullRatio_pt_mul c v hv i j h)
end GlobalTheory.ProjFlat
