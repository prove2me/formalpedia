-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.PT.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:16:41.912298+00:00
-- url     : https://prove2.me/submissions/66b4fb88-fc5c-41a6-b0d2-6f930a0238aa

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
import Theorems.hex_76.hex_22.Thm_Formalism_FourierDecayAlt_TL_PT_mulL
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.TL
namespace PT
theorem _root_.solution (ε Y : ℂ) (l : List (A × A × A)) :
    PT l.length (fun s => (l.map fun x => (!![algebraMap ℂ A (Y + ε * s) + x.1, -x.2.1; x.2.2, 0] :
      Matrix (Fin 2) (Fin 2) A)).prod 0 0) (algebraMap ℂ A (ε ^ l.length)) ∧
    PT l.length (fun s => (l.map fun x => (!![algebraMap ℂ A (Y + ε * s) + x.1, -x.2.1; x.2.2, 0] :
      Matrix (Fin 2) (Fin 2) A)).prod 1 0) 0 := by
  induction l with
  | nil =>
    refine ⟨(PT.const 1).congr (fun s => by simp) (by simp), (PT.const 0).congr (fun s => by simp) rfl⟩
  | cons x l ih =>
    obtain ⟨h0, h1⟩ := ih
    have hA := (h0.mulL (algebraMap ℂ A Y)).up
    have hB := (h0.mulL (algebraMap ℂ A ε)).mulS
    have hC := (h0.mulL x.1).up
    have hD := (h1.mulL (-x.2.1)).up
    have hE := (h0.mulL x.2.2).up
    refine ⟨((hA.add hB).add (hC.add hD)).congr (fun s => ?_) ?_, hE.congr (fun s => ?_) ?_⟩
    · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
      rw [Algebra.smul_def, map_add, mul_comm ε s, map_mul]
      noncomm_ring
    · simp [pow_succ', map_mul]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp
end PT
end Formalism.FourierDecayAlt.TL
