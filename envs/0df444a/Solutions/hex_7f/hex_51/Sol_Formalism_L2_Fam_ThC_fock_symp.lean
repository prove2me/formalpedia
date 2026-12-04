-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.fock_symp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:17:48.485477+00:00
-- url     : https://prove2.me/submissions/7880a662-5594-4c42-b306-a6f40f7a3e9d

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
import Theorems.hex_6a.hex_78.Thm_Formalism_L2_Fam_ThC_hHom_smul
import Theorems.hex_e7.hex_ef.Thm_Formalism_L2_Fam_ThC_hHom_real
import Theorems.hex_9d.hex_0c.Thm_Formalism_L2_Fam_ThC_iE_cmp
import Theorems.hex_f9.hex_99.Thm_Formalism_L2_Fam_ThC_fockJ_apply
import Theorems.hex_ca.hex_9e.Thm_Formalism_L2_Fam_ThC_cmpAt_cA
import Theorems.hex_6f.hex_7e.Thm_Formalism_L2_Theta_hHom_actHom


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
theorem _root_.solution (s : GA D V) (t : GA D W) {x : WA V W} (hx : IsRealW V W x) (y : WA V W) :
    sympl V W (fockJ s t x) (fockJ s t y) = sympl V W x y := by
  have e : cA D (iE D) * iE D * hHom V W y x = hHom V W y x := by
    refine ae_ext' (fun τ => ?_) ?_
    · rw [RingHom.map_mul, RingHom.map_mul, cmpAt_cA, iE_cmp, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    · rw [RingHom.map_mul, hHom_real hx, mul_zero]
  unfold sympl
  rw [fockJ_apply, fockJ_apply, hHom_smul, hHom_actHom, e]
end Formalism.L2.Fam.ThC
