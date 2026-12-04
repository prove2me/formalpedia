-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.ptInj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:53:40.512512+00:00
-- url     : https://prove2.me/submissions/79ba1141-6716-4d8c-9d67-282fd2ee0140

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Theorems.hex_c5.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_lp_smul_map
import Theorems.hex_c3.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_inv_mv
import Theorems.hex_6c.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_res_ne
import Theorems.hex_10.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dn_bwd
import Theorems.hex_ef.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_ptz_sub
import Theorems.hex_09.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mem_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) : PtInj T := by
  rintro v c g _ γ η κ hD x x' y ⟨z, hzx, s, hs, hz, hy⟩ ⟨z', hzx', s', hs', hz', hy'⟩
  obtain ⟨w, hw, hpw⟩ := ptz_sub T z z' s s' hz hz' hy hy'
  rw [sub_self, smul_zero] at hpw
  have hwP : w.1 ∈ T.atT.Pv v • Lk T.atT 0 (Nat.zero_le _) v c := (T.lv0.prk_ker v c w).1 hpw
  have hb := lp_smul_map _ ((γ.1⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E)
    _ _ (dn_bwd T hD) _ hwP
  rw [hw, ← Matrix.mulVec_smul, inv_mv] at hb
  obtain ⟨t, ht, htd⟩ := (rlv_mem_locP _ _ _).1 hb
  have h0 : T.lv0.pr v _ ((t * (s * s')) • (z - z')) = 0 := by
    refine (T.lv0.pr_ker v _ _).2 ?_
    show (t * (s * s')) • (z.1 - z'.1) ∈ _
    rw [mul_smul]
    exact htd
  rw [T.lv0.pr_smul, map_sub, hzx, hzx'] at h0
  have hne : T.atT.res v (t * (s * s')) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (res_ne T ht) (mul_ne_zero (res_ne T hs) (res_ne T hs'))
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hne)
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
