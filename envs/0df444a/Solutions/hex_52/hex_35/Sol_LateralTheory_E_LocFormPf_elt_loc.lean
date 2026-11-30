-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.elt_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:10:08.031378+00:00
-- url     : https://prove2.me/submissions/71216c77-9915-4a3e-9a63-1608592c08f7

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
import Theorems.hex_a3.hex_85.Thm_LateralTheory_E_LocFormPf_loc_top
import Theorems.hex_af.hex_7e.Thm_LateralTheory_E_LocFormPf_loc_and
import Theorems.hex_33.hex_3d.Thm_LateralTheory_E_LocFormPf_S_zero
import Theorems.hex_95.hex_27.Thm_LateralTheory_E_LocFormPf_S_add
import Theorems.hex_c6.hex_9e.Thm_LateralTheory_E_LocFormPf_S_smul
import Theorems.hex_fc.hex_04.Thm_LateralTheory_E_LocFormPf_res_add
import Theorems.hex_b1.hex_59.Thm_LateralTheory_E_LocFormPf_res_smul
import Theorems.hex_e7.hex_cf.Thm_LateralTheory_E_LocFormPf_res_zero
import Theorems.hex_79.hex_73.Thm_LateralTheory_E_LocFormPf_single_loc
import Theorems.hex_72.hex_08.Thm_LateralTheory_E_L_prim_locPf_c1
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
theorem _root_.solution (q : ℕ) [NeZero q] (i : ℤ) {V : Scheme.{0}} (ζ : Prim q Γ(V, ⊤)) (f : Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q)) :
    Loc V fun W k => ∃ c : ULift.{1} (ZMod q), Sec.res k (S q i V f) = c • twGen i (ζ.map k.appTop.hom) := by
  induction f using Finsupp.induction_linear with
  | zero => exact loc_top fun W k => ⟨0, by rw [S_zero, res_zero, zero_smul]⟩
  | add f g hf hg =>
    refine LateralTheory.E.L_prim_locPf.loc_mono' (loc_and hf hg) fun W k ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ => ⟨c1 + c2, ?_⟩
    rw [S_add, res_add, h1, h2, add_smul]
  | single ξ a =>
    refine LateralTheory.E.L_prim_locPf.loc_mono' (single_loc q i ζ ξ) fun W k ⟨c, h⟩ => ⟨a * c, ?_⟩
    have h3 : Finsupp.single ξ a = a • Finsupp.single ξ (1 : ULift.{1} (ZMod q)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h3, S_smul, res_smul, h, mul_smul]
end LateralTheory.E.LocFormPf
