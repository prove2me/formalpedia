-- Prove2me | solution 1 for GlobalTheory.HomFixUniv.MapIff.gs_eval_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:56:14.641609+00:00
-- url     : https://prove2.me/submissions/3d5b1ec4-0842-4608-a529-b900c679624d

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_79.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFormsIffProportionalPullbacks
import Theorems.hex_d4.hex_c3.Thm_GlobalTheory_HomFixUniv_MapIff_gsH_apply
import Theorems.hex_ee.hex_be.Thm_P2M_GlobalTheory_HomFixUniv_MapIff_gs_eval_Hom_be58d006b22f
import Theorems.hex_eb.hex_eb.Thm_GlobalTheory_HomFixUniv_MapIff_gs_cst_gc
import Theorems.hex_ac.hex_d7.Thm_GlobalTheory_HomFixMat_IsPullD_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv GlobalTheory.HomFixUniv.MapIff
variable {X Z : Scheme.{0}}
namespace GlobalTheory.HomFixUniv.MapIff
theorem _root_.solution {R σ : Type} [CommRing R] (f : X ⟶ Sp R) (r : Z ⟶ X) (z : Z) (U : X.Opens) (h : r z ∈ U)
    (x : σ → Γ(X, U)) (F : MvPolynomial σ R) :
    gs r z U (MvPolynomial.eval₂Hom (GlobalTheory.AbLaw.cst f U) x F) =
      MvPolynomial.eval₂Hom (gc (r ≫ f) z) (fun j => gs r z U (x j)) F := by
  rw [gs_eval₂Hom r z U h, show (gsH r z U h).comp (GlobalTheory.AbLaw.cst f U) = gc (r ≫ f) z from
    RingHom.ext fun c => (gsH_apply r z U h _).trans (gs_cst_gc f r z U h c)]
end GlobalTheory.HomFixUniv.MapIff
