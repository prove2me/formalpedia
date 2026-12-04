-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.fockCxEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:23:30.26461+00:00
-- url     : https://prove2.me/submissions/d84c1169-9936-4956-bfdb-09bd09bcc6e5

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
import Theorems.hex_8b.hex_24.Thm_Formalism_L2_Fam_ThC_cartan_pt
import Theorems.hex_a2.hex_b1.Thm_Formalism_L2_Fam_ThC_actHom_mul
import Theorems.hex_cd.hex_33.Thm_Formalism_L2_Fam_ThC_actHom_smul
import Theorems.hex_dc.hex_74.Thm_Formalism_L2_Fam_ThC_iE_fin
import Theorems.hex_f9.hex_99.Thm_Formalism_L2_Fam_ThC_fockJ_apply
import Theorems.hex_f8.hex_9e.Thm_Formalism_L2_Fam_ThC_fock_pos
import Theorems.hex_23.hex_76.Thm_Formalism_L2_Fam_ThC_fock_val
import Theorems.hex_58.hex_45.Thm_Formalism_L2_Fam_ThC_fock_cont
import Theorems.hex_67.hex_d3.Thm_Formalism_L2_Fam_ThC_fock_sq
import Theorems.hex_7f.hex_51.Thm_Formalism_L2_Fam_ThC_fock_symp
import Theorems.hex_b6.hex_8d.Thm_Formalism_L2_Fam_ThC_mat_ext
import Theorems.hex_61.hex_bf.Thm_Formalism_L2_Theta_xi_zero_im_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (D : D7) : FockCxEx D := by
  intro V W _ hV hW
  obtain ⟨s, s1, s2, s3, s4⟩ := cartan_pt V hV
  obtain ⟨t, t1, t2, t3, t4⟩ := cartan_pt W hW
  refine ⟨fockJ s t, fock_cont s t, fun x _ => ?_, fun x hx => fock_sq s2 t2 hx, fun x y hx _ => fock_symp s t hx y,
    fun k k' hk hk' x _ => ?_, -1, Or.inr rfl, fun x hx => ⟨fun τ => ?_, fun h => ?_⟩⟩
  · refine Matrix.ext fun i j => ?_
    show finPart D (iE D * actHom V W s t x i j) = 0
    rw [RingHom.map_mul, iE_fin, zero_mul]
  · rw [fockJ_apply, fockJ_apply, actHom_smul, actHom_mul, actHom_mul, s3 k hk, t3 k' hk']
  · rw [fock_val, neg_one_mul, neg_neg]
    exact mul_nonneg (mul_nonneg zero_le_two (xi_zero_im_pos D τ).le) (fock_pos τ (s4 τ) (t4 τ) x).1
  · refine mat_ext (fun τ => ?_) (hx.trans (Matrix.map_zero _ (RingHom.map_zero _)).symm)
    have e := h τ
    rw [fock_val, neg_eq_zero, mul_eq_zero] at e
    rw [(fock_pos τ (s4 τ) (t4 τ) x).2 (e.resolve_left (mul_pos two_pos (xi_zero_im_pos D τ)).ne'),
      Matrix.map_zero _ (RingHom.map_zero _)]
end Formalism.L2.Fam.ThC
