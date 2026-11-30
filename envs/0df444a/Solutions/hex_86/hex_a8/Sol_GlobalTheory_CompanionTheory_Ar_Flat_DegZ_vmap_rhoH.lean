-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap_rhoH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:40:38.948758+00:00
-- url     : https://prove2.me/submissions/ae476489-8d6d-4003-91cb-45afaffa5491

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Theorems.hex_27.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_bil_map
import Theorems.hex_c0.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_map_mulVec__becf8706243a
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_rho_map
import Theorems.hex_ff.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Conj_rhoH_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ
open Module
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ
theorem _root_.solution {f : R →+* S} {B : Germ.FB R d O} {B₂ : Germ.FB S d O} (h : IsMapOf f B B₂) (a : O)
    (y : (Fin d → R) × (Fin d → R)) : vmap f (rhoH B a y) = rhoH B₂ a (vmap f y) := by
  rw [rhoH_apply, rhoH_apply, rho_map h, rho_map h, h.ad, bil_map]
  refine Prod.ext ?_ ?_
  · exact map_mulVec' f _ _
  · have h1 := map_mulVec' f (rho B (star a)).transpose y.2
    have h2 := map_mulVec' f (bil (B.ad a) 1 1).transpose y.1
    rw [Matrix.transpose_map] at h1 h2
    change (fun i => f (((rho B (star a)).transpose.mulVec y.2 - (bil (B.ad a) 1 1).transpose.mulVec y.1) i)) = _
    change _ = ((rho B (star a)).map f).transpose.mulVec (fun i => f (y.2 i)) -
      ((bil (B.ad a) 1 1).map f).transpose.mulVec fun i => f (y.1 i)
    rw [← Matrix.transpose_map, ← Matrix.transpose_map] at *
    rw [← h1, ← h2]
    funext i
    simp
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ
