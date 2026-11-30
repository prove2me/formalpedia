-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.TwLocGenPf.TwLocGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:06:18.631115+00:00
-- url     : https://prove2.me/submissions/bec6b73d-1792-4803-8e37-3fbc776494d7

import Definitions.hex_69.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPfSec
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Theorems.hex_7b.hex_f4.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPf_res_comp
import Theorems.hex_08.hex_f2.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_AlgPow_of
import Theorems.hex_f9.hex_41.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_TwSecLoc_of_alg
import Theorems.hex_44.hex_ef.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_loc_bind
import Theorems.hex_8f.hex_63.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_loc_mono
import Theorems.hex_57.hex_b0.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_loc_surj
import Theorems.hex_36.hex_1b.Thm_LateralTheory_E_H2CurveOrder_TwLocGenPfSec_loc_true


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.TwLocGenPf
open LateralTheory.E.H2CurveOrder.TwLocGenPfSec
namespace LateralTheory.E.H2CurveOrder.TwLocGenPf
theorem _root_.solution : LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.TwLocGen := by
  intro q _ U y
  have hT := TwSecLoc_of_alg AlgPow_of
  refine loc_bind (loc_surj (twF q 1) U y) ?_
  rintro V g ⟨x, hx⟩
  by_cases hP : Nonempty (Prim q Γ(V, ⊤))
  · obtain ⟨ζ⟩ := hP
    refine loc_mono (hT q 1 V ζ (Sec.res g y)) ?_
    rintro W h ⟨c, hc⟩
    right
    exact ⟨ζ.map h.appTop.hom, c, by rw [res_comp]; exact hc⟩
  · have hx0 : x = 0 := by
      haveI : IsEmpty (Prim q Γ(V, ⊤)) := not_nonempty_iff.mp hP
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have : z = 0 := Subsingleton.elim _ _
      rw [this]; rfl
    refine loc_mono (loc_true V) ?_
    intro W h _
    left
    have hx' : Sec.res (F := tw q 1) g y = ofRings.sec (twF q 1) V x := hx
    rw [res_comp, hx', hx0]
    have h0 : ofRings.sec (twF q 1) V 0 = 0 :=
      map_zero ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q 1)).app (op V)).hom
    rw [h0]
    exact map_zero _
end LateralTheory.E.H2CurveOrder.TwLocGenPf
