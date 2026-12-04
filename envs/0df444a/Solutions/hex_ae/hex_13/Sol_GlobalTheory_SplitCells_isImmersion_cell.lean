-- Prove2me | solution 1 for GlobalTheory.SplitCells.isImmersion_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:50:30.547304+00:00
-- url     : https://prove2.me/submissions/69a4b342-df72-4c2b-a745-721ed890efb5

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
import Theorems.hex_4b.hex_31.Thm_GlobalTheory_SplitCells_lin_hom
import Theorems.hex_e6.hex_2c.Thm_P2M_GlobalTheory_SplitCells_eval__lin_58ddbb5c161c
import Theorems.hex_48.hex_18.Thm_GlobalTheory_SplitCells_mulVec_inv
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_ProjPoint_awayLift_mk_mul
import Theorems.hex_d5.hex_79.Thm_P2M_GlobalTheory_ProjPoint_ofHom_eq_away__d7d4db5ef24f
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}
variable {Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R} {Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R} (h : Q' * Q = 1)
include h
namespace GlobalTheory.SplitCells
theorem _root_.solution (c : Fin (r + 1)) (hv) :
    IsImmersion (pt (C : R →+* MvPolynomial (Fin r) R) ((Q.map C).mulVec (tv R c)) hv) := by
  have he : ∀ k, eval₂Hom (C : R →+* MvPolynomial (Fin r) R) ((Q.map C).mulVec (tv R c)) (lin (Q' k)) = tv R c k :=
    fun k => by rw [coe_eval₂Hom, eval₂_lin, mulVec_inv _ h]
  have h1 : eval₂Hom (C : R →+* MvPolynomial (Fin r) R) ((Q.map C).mulVec (tv R c)) (lin (Q' c)) = 1 := by
    rw [he, tv, Fin.insertNth_apply_same]
  have hu : IsUnit (eval₂Hom (C : R →+* MvPolynomial (Fin r) R) ((Q.map C).mulVec (tv R c)) (lin (Q' c))) :=
    h1 ▸ isUnit_one
  have hm : lin (Q' c) ∈ grading R N 1 := lin_hom _
  rw [pt, ProjPoint.ofHom_eq_awayι _ _ _ one_pos hm hu]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (ProjPoint.awayLift (grading R N) _ _ hu))) := by
    refine IsClosedImmersion.spec_of_surjective _ fun p => ?_
    change p ∈ (ProjPoint.awayLift (grading R N) _ _ hu).range
    induction p using MvPolynomial.induction_on with
    | C a =>
      have := ProjPoint.awayLift_mk_mul (grading R N) _ hu hm 0 (C a) (isHomogeneous_C _ a)
      rw [pow_zero, mul_one, eval₂Hom_C] at this
      exact ⟨_, this⟩
    | add F G hF hG => exact add_mem hF hG
    | mul_X F k hF =>
      refine mul_mem hF ?_
      have := ProjPoint.awayLift_mk_mul (grading R N) _ hu hm 1 (lin (Q' (c.succAbove k))) (lin_hom _)
      rw [h1, one_pow, mul_one, he] at this
      exact ⟨_, this.trans (Fin.insertNth_apply_succAbove (α := fun _ => MvPolynomial (Fin r) R) c 1 X k)⟩
  infer_instance
end GlobalTheory.SplitCells
