-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:18.866906+00:00
-- url     : https://prove2.me/submissions/8cdbb134-e744-447e-a17b-3787fb3f5aa9

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_cb.hex_1b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_fn
import Theorems.hex_ca.hex_ca.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_ev
import Theorems.hex_b8.hex_8d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_diag_smul
import Theorems.hex_8b.hex_47.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_mul__11adf7a2fe68
import Theorems.hex_5e.hex_f5.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_dz
import Theorems.hex_43.hex_d1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_fns
import Theorems.hex_4b.hex_c1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mat_prod_mem
import Theorems.hex_c0.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDr
import Theorems.hex_22.hex_82.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrb
import Theorems.hex_74.hex_1d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGG
import Theorems.hex_49.hex_19.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGGi
import Theorems.hex_43.hex_74.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_clF
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi
import Theorems.hex_cc.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_ci
import Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
import Theorems.hex_2d.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_b_49eb7baf2e25


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) {X : MA.A P (MA.DQ P)} (hX : X ∈ hats L) : X ∈ locAlg P := by
  have hp : ∀ l, L.p l ∈ locAlg P := fun l => by rw [hM.1]; exact loc_ev _ _
  have hpb : ∀ l, L.pb l ∈ locAlg P := fun l => by rw [hM.2.1]; exact loc_ev _ _
  have hn : L.nab ∈ locAlg P := by
    rw [hM.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact loc_diag_smul _ _ _ (loc_dz _ _ _) (by rw [sc_mul']; exact mul_mem (loc_fn _ _) (loc_fn _ _))
  have hns : L.nabs ∈ locAlg P := by
    rw [hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    refine loc_diag_smul _ _ _ ?_ (by rw [sc_mul']; exact mul_mem (loc_fn _ _) (loc_fn _ _))
    rw [MA.sc, map_neg]
    exact neg_mem (loc_dz _ _ _)
  have F := fun {f} (hf : f ∈ Subring.closure L.fns) => loc_fns hM hf
  have hT : ∀ Y i j, L.Tprod Y i j ∈ locAlg P := fun Y => mat_prod_mem _ _ fun X hX i j => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hX)
    fin_cases i <;> fin_cases j
    · exact add_mem (Subalgebra.algebraMap_mem _ _) (hp l)
    · exact neg_mem (F (clF L (RuleGD.m_c L l)))
    · exact F (clF L (RuleGD.m_ci L l))
    · exact zero_mem _
  have hTv : ∀ Y i j, L.Tvprod Y i j ∈ locAlg P := fun Y => mat_prod_mem _ _ fun X hX i j => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hX)
    fin_cases i <;> fin_cases j
    · exact sub_mem (Subalgebra.algebraMap_mem _ _) (hpb l)
    · exact neg_mem (F (clF L (RuleGD.m_cb L l)))
    · exact F (clF L (RuleGD.m_cbi L l))
    · exact zero_mem _
  rcases hX with (((⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨y, rfl⟩)
  · exact mul_mem (F (cDr L)) (hT y 0 0)
  · exact mul_mem (mul_mem (F (cDrb L)) (F (cGG L))) (add_mem (mul_mem (sub_mem (neg_mem hn)
      (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (F (cζb L)) (F (cGGi L))))) (hT y 0 0)) (hT y 1 0))
  · exact mul_mem (F (cDrb L)) (hTv y 0 0)
  · exact mul_mem (mul_mem (F (cDr L)) (F (cGG L))) (add_mem (mul_mem (sub_mem (neg_mem hns)
      (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (F (cζ L)) (F (cGGi L))))) (hTv y 0 0)) (hTv y 1 0))
end Formalism.FourierDecayAlt.P.NormalFormRelations
