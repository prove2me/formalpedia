-- Prove2me | solution 1 for GlobalTheory.ProjCone.exists_evalAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:50:26.12173+00:00
-- url     : https://prove2.me/submissions/4ac44c79-78fb-4620-922b-72a62bf40539

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_92.hex_c5.Thm_GlobalTheory_ProjCone_mk_one_mul_invCoord
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_ProjCone_val_dehom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.ProjCone
variable {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) [GradedAlgebra (quotGrading I)]
namespace GlobalTheory.ProjCone
theorem _root_.solution (c : σ) (p : σ → ℂ) (hp : ∀ F ∈ I, eval p F = 0) (hc : p c ≠ 0) :
    ∃ e : HomogeneousLocalization.Away (quotGrading I) (coord I c) →+* ℂ,
      ∀ F, e (dehom I c F) = eval (fun c' => p c' / p c) F := by
  let ψA : (MvPolynomial σ ℂ ⧸ I) →+* ℂ := Ideal.Quotient.lift I (eval p) hp
  have hψA : ∀ q, ψA (coord I q) = p q := fun q => by simp [ψA, coord]
  have hu : IsUnit (ψA (coord I c)) := by rw [hψA]; exact hc.isUnit
  let ψL : Localization.Away (coord I c) →+* ℂ := IsLocalization.Away.lift (coord I c) hu
  have h1 : ∀ a, ψL (Localization.mk a 1) = ψA a := fun a => by
    rw [Localization.mk_one_eq_algebraMap]
    exact IsLocalization.Away.lift_eq _ _ _
  have h2 : ψL (invCoord I c) = (p c)⁻¹ := by
    have := congrArg ψL (mk_one_mul_invCoord I c)
    rw [map_mul, h1, hψA, map_one] at this
    exact eq_inv_of_mul_eq_one_right this
  refine ⟨ψL.comp (algebraMap _ (Localization.Away (coord I c))), fun F => ?_⟩
  show ψL (dehom I c F).val = _
  rw [val_dehom, eval₂_comp_left]
  have h3 : ψL.comp (algebraMap ℂ (Localization.Away (coord I c))) = RingHom.id ℂ := by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ ⧸ I) (Localization.Away (coord I c)),
      IsLocalization.Away.lift_eq]
    show eval p (C a) = a
    simp
  rw [h3, eval₂_id]
  congr 2
  funext q
  simp only [Function.comp_apply, map_mul, h1, h2, hψA, div_eq_mul_inv]
end GlobalTheory.ProjCone
