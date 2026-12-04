-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.fock_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:15:17.294408+00:00
-- url     : https://prove2.me/submissions/6f594904-8b50-4f2c-b2eb-1d241ea3bc6f

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
import Theorems.hex_a2.hex_b1.Thm_Formalism_L2_Fam_ThC_actHom_mul
import Theorems.hex_0f.hex_b0.Thm_Formalism_L2_Fam_ThC_actHom_one
import Theorems.hex_cd.hex_33.Thm_Formalism_L2_Fam_ThC_actHom_smul
import Theorems.hex_9d.hex_0c.Thm_Formalism_L2_Fam_ThC_iE_cmp
import Theorems.hex_f9.hex_99.Thm_Formalism_L2_Fam_ThC_fockJ_apply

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
theorem _root_.solution {s : GA D V} {t : GA D W} (s2 : s * s = 1) (t2 : t * t = 1) {x : WA V W} (hx : IsRealW V W x) :
    fockJ s t (fockJ s t x) = -x := by
  rw [fockJ_apply, fockJ_apply, actHom_smul, actHom_mul, s2, t2, actHom_one, smul_smul]
  refine Matrix.ext fun i j => ?_
  have e : finPart D (x i j) = 0 := congrFun (congrFun hx i) j
  show iE D * iE D * x i j = -x i j
  refine ae_ext' (fun τ => ?_) ?_
  · rw [RingHom.map_mul, RingHom.map_mul, iE_cmp, Complex.I_mul_I, RingHom.map_neg, neg_one_mul]
  · rw [RingHom.map_mul, RingHom.map_neg, e, mul_zero, neg_zero]
end Formalism.L2.Fam.ThC
