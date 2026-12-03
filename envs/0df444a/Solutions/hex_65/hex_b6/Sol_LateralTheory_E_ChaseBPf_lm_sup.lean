-- Prove2me | solution 1 for LateralTheory.E.ChaseBPf.lm_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T20:40:22.977121+00:00
-- url     : https://prove2.me/submissions/f90f53d8-2c03-439d-a642-e5e2eca4a6bf

import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Definitions.hex_00.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_ChaseBPf
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
  LateralTheory.E.StepKPf.ChasePf
open LateralTheory LateralTheory.E LateralTheory.E.ChaseBPf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.ChaseBPf
theorem _root_.solution {D : J ⥤ Scheme.{0}} (c : Cone D) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U V : X.Opens)
    (h : U ⊔ V = ⊤) : lm c e U ⊔ lm c e V = ⊤ := by
  rw [lm, lm, ← Scheme.Hom.preimage_sup, h, Scheme.Hom.preimage_top]
end LateralTheory.E.ChaseBPf
