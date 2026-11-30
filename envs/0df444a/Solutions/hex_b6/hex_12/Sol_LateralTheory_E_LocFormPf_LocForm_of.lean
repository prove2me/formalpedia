-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.LocForm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:12:07.417458+00:00
-- url     : https://prove2.me/submissions/60e4b4a9-0a1e-404d-b5c4-4674547bb89a

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
import Theorems.hex_1a.hex_3d.Thm_LateralTheory_E_LocFormPf_loc_trans
import Theorems.hex_1b.hex_1b.Thm_LateralTheory_E_LocFormPf_res_comp
import Theorems.hex_34.hex_80.Thm_LateralTheory_E_LocFormPf_prim_map_comp
import Theorems.hex_95.hex_c5.Thm_LateralTheory_E_LocFormPf_Q_stable
import Theorems.hex_52.hex_35.Thm_LateralTheory_E_LocFormPf_elt_loc
import Theorems.hex_41.hex_7f.Thm_P2M_LateralTheory_E_L_prim_locPf_loc_mono__5410864c0338


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution : LateralTheory.E.LCSurjPf.LocForm := by
  intro q _ i B _ ζ y
  have key : Loc (Spec (CommRingCat.of B)) (Q q i (gam ζ) y) := by
    apply loc_trans (Q_stable q i (gam ζ) y)
    refine ⟨_, Presheaf.imageSieve_mem Scheme.etaleTopology (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q i))
      (U := op (Spec (CommRingCat.of B))) y, fun V g hg => ?_⟩
    obtain ⟨x, hx⟩ := hg
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (x : (twF q i).obj Γ(V, ⊤))
    have hy : Sec.res g y = S q i V f := by
      refine (hx.symm : _ = ofRings.sec (twF q i) V x).trans ?_
      exact (congrArg (ofRings.sec (twF q i) V) hf).symm
    refine LateralTheory.E.L_prim_locPf.loc_mono' (elt_loc q i ((gam ζ).map g.appTop.hom) f) fun W k ⟨c, hc⟩ => ⟨c, ?_⟩
    rw [res_comp, prim_map_comp, hy, hc]
  refine LateralTheory.E.L_prim_locPf.loc_mono' key fun V g ⟨c, hc⟩ => ⟨c.down, ?_⟩
  rw [hc, ← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod q))]
  have hcv : ((c.down.val : ℕ) : ULift.{1} (ZMod q)) = c := by
    apply ULift.ext
    rw [ULift.down_natCast, ZMod.natCast_zmod_val]
  rw [hcv]
end LateralTheory.E.LocFormPf
