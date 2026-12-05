-- Prove2me | solution 1 for GlobalTheory.GlueVecLattice.isSDIn_glueLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:29.666796+00:00
-- url     : https://prove2.me/submissions/279cce6c-efac-43f7-aabc-07c26dcee8da

import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_f9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticeSelfDualPrimitiveMeet
import Theorems.hex_43.hex_b3.Thm_GlobalTheory_GlueVecLattice_vA_flat
import Theorems.hex_bd.hex_33.Thm_GlobalTheory_GlueVecLattice_mem_of_coords
import Theorems.hex_fd.hex_58.Thm_GlobalTheory_GlueVecLattice_coords_of_mem_hat
import Theorems.hex_b3.hex_04.Thm_GlobalTheory_GlueVecLattice_mem_flatSp
import Theorems.hex_ac.hex_e7.Thm_GlobalTheory_GlueVecLattice_glueLat_fg
import Theorems.hex_59.hex_7c.Thm_GlobalTheory_GlueVecLattice_span_glueLat
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_50.hex_02.Thm_GlobalTheory_AdIsom_hA_mem_of_forall
import Theorems.hex_7c.hex_45.Thm_GlobalTheory_AdIsom_hA_vA
import Theorems.hex_c2.hex_f9.Thm_GlobalTheory_AdIsom_inc_mem_iff
import Theorems.hex_84.hex_23.Thm_GlobalTheory_AdIsom_mem_hat_glueLat_iff_dual
import Theorems.hex_e9.hex_ec.Thm_GlobalTheory_AdIsom_vA_mem_hat
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.GlueVecLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V} {u : D.what₂.Word}
namespace GlobalTheory.GlueVecLattice
theorem _root_.solution (h : IsLine Y X ι z u) {L₀ : Lat X} (hL : Submodule.IsLattice D.host.E L₀) {x₀ : X.V}
    (hg : IsGlueVec X u L₀ (vA X x₀)) : IsSDIn Y (flatSp Y X ι z) (glueLat Y X ι z u L₀ x₀) := by
  refine ⟨glueLat_fg hL x₀, span_glueLat hL x₀, fun y hy => ?_⟩
  obtain ⟨x, t, rfl⟩ := (mem_flatSp y).1 hy
  have key := mem_hat_glueLat_iff_dual h hg (vA X x) (inc D t)
  rw [← vA_flat] at key
  constructor
  · intro hm x' hx'
    rw [← inc_mem_iff, ← hA_vA]
    exact key.1 (vA_mem_hat Y hm) _ (vA_mem_hat Y hx')
  · intro H
    have h1 := coords_of_mem_hat h hL (key.2 (hA_mem_of_forall ?_))
    · exact mem_of_coords h1.1 h1.2
    · rintro _ ⟨x', hx', rfl⟩
      change hA Y (vA Y x') _ ∈ _
      rw [hA_vA, inc_mem_iff]
      exact H x' hx'
end GlobalTheory.GlueVecLattice
