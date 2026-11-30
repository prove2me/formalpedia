-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.single_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:07:38.517712+00:00
-- url     : https://prove2.me/submissions/4a178152-5b65-48d4-830e-979803e8db2b

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
import Theorems.hex_2b.hex_e4.Thm_LateralTheory_E_LocFormPf_S_single
import Theorems.hex_d5.hex_8f.Thm_LateralTheory_E_LocFormPf_S_res_single
import Theorems.hex_88.hex_71.Thm_LateralTheory_E_LocFormPf_S_rel
import Theorems.hex_cd.hex_e3.Thm_LateralTheory_E_L_prim_locPf_algPow
import Theorems.hex_08.hex_e3.Thm_LateralTheory_E_L_prim_locPf_c2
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
theorem _root_.solution (q : ℕ) [NeZero q] (i : ℤ) {V : Scheme.{0}} (ζ ξ : Prim q Γ(V, ⊤)) :
    Loc V fun W k => ∃ c : ULift.{1} (ZMod q), Sec.res k (S q i V (Finsupp.single ξ 1)) = c • twGen i (ζ.map k.appTop.hom) := by
  refine LateralTheory.E.L_prim_locPf.loc_mono' (LateralTheory.E.L_prim_locPf.c2 LateralTheory.E.L_prim_locPf.algPow q V ζ ξ)
    fun W k ⟨e, he⟩ => ⟨ULift.up ((e ^ i : (ZMod q)ˣ) : ZMod q), ?_⟩
  rw [S_res_single, S_rel q i W (ζ.map k.appTop.hom) (ξ.map k.appTop.hom) e he, S_single]
end LateralTheory.E.LocFormPf
