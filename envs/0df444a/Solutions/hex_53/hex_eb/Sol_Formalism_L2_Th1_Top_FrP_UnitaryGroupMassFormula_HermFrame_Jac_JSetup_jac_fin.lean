-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.jac_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:27:51.977486+00:00
-- url     : https://prove2.me/submissions/f2ce597e-f3ab-4dd2-8791-9d821b0b8714

import Definitions.hex_4b.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_HfSelfProj
import Definitions.hex_39.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_InsSuccAbove
import Theorems.hex_0f.hex_0c.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_sum_mulVec__72a85420805d
import Theorems.hex_55.hex_62.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul_sum__44daade31b49
import Theorems.hex_ab.hex_e3.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_mulVec_ins
import Theorems.hex_78.hex_25.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul_ins
import Theorems.hex_9d.hex_1f.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_cv_ins
import Theorems.hex_25.hex_a7.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_ins
import Theorems.hex_29.hex_ce.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_IntV_ins
import Theorems.hex_89.hex_43.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_ext_drop
import Theorems.hex_6d.hex_80.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_UM_drop
import Theorems.hex_b3.hex_10.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_IntV_proj
import Theorems.hex_cc.hex_c1.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_exists_unit_vec
import Theorems.hex_10.hex_0e.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_proj_proj
import Theorems.hex_ef.hex_19.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_proj_self
import Theorems.hex_da.hex_ed.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_self_proj
import Theorems.hex_34.hex_d9.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_mulVec_proj
import Theorems.hex_5a.hex_e2.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_ne_zero_of_not_NU
import Theorems.hex_db.hex_88.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul_proj
import Theorems.hex_0d.hex_8e.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_Herm__p_474063612489
import Theorems.hex_83.hex_35.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_IntM__p_3eec0f98f93d
import Theorems.hex_13.hex_b0.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_UM__p_767769851194
import Theorems.hex_c1.hex_78.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup__p_mulVec_self_e8e7201cacd7
import Theorems.hex_17.hex_7d.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_not_NU___4b1fcb800023
import Theorems.hex_51.hex_a0.Thm_P2M_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_vecMul__p_self_ea7b3142ba40


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
open Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
variable {K : Type*} [Field K] (S : JSetup K)
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
theorem _root_.solution : ∀ (m : ℕ) (Γ : Matrix (Fin m) (Fin m) K), S.IntM Γ → S.Herm Γ → S.UM Γ →
    ∃ (k : ℕ) (v : Fin k → Fin m → K), (∀ c, S.IntV (v c)) ∧
      (∀ c c', S.hf Γ (v c) (v c') = if c = c' then 1 else 0) ∧
      ∑ c, vecMulVec (Γ *ᵥ v c) (S.cv (v c) ᵥ* Γ) = Γ
  | 0, Γ, _, _, _ => ⟨0, Fin.elim0, fun c => c.elim0, fun c => c.elim0, by ext i; exact i.elim0⟩
  | m + 1, Γ, hΓ, hH, hU => by
    by_cases h0 : Γ = 0
    · exact ⟨0, Fin.elim0, fun c => c.elim0, fun c => c.elim0, by simp [h0]⟩
    obtain ⟨a, i, ha, hai, haa⟩ := S.exists_unit_vec hΓ hH hU h0
    have hG := S.IntM_Γp hΓ ha
    have hHG := S.Herm_Γp hΓ hH ha
    have hUG := S.UM_Γp hΓ hH hU ha haa
    have hGa := S.Γp_mulVec_self (Γ := Γ) haa
    have haG := S.vecMul_Γp_self (Γ := Γ) haa
    set G := S.Γp Γ a with hG_def
    obtain ⟨k, v'', hvI, hvo, hvs⟩ := solution m (G.submatrix i.succAbove i.succAbove)
      (fun s t => hG _ _) (fun s t => hHG _ _) (S.UM_drop i hUG ha hai hGa haG)
    have hai0 : a i ≠ 0 := S.ne_zero_of_not_NU hai
    have hσa : S.σ (a i) ≠ 0 := S.ne_zero_of_not_NU (S.not_NU_σ (ha i) hai)
    set v' : Fin k → Fin (m + 1) → K := fun c => ins i (v'' c) with hv'_def
    have hv'I : ∀ c, S.IntV (v' c) := fun c => S.IntV_ins i (hvI c)
    have hv'o : ∀ c c', S.hf G (v' c) (v' c') = if c = c' then 1 else 0 := fun c c' => by
      rw [hv'_def, S.hf_ins, hvo]
    have hv's : ∑ c, vecMulVec (G *ᵥ v' c) (S.cv (v' c) ᵥ* G) = G := by
      apply S.ext_drop i hai0 hσa _ hGa _ haG
      · intro s t
        rw [Matrix.sum_apply]
        conv_rhs => rw [← submatrix_apply G i.succAbove i.succAbove s t, ← hvs, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [vecMulVec_apply, hv'_def, S.cv_ins, mulVec_ins, vecMul_ins]
      · rw [sum_mulVec']
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [vecMulVec_mulVec, ← dotProduct_mulVec, hGa, dotProduct_zero, op_smul_eq_smul, zero_smul]
      · rw [vecMul_sum']
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [vecMul_vecMulVec, dotProduct_mulVec, haG, zero_dotProduct, zero_smul]
    refine ⟨k + 1, Fin.cons a (fun c => S.proj Γ a (v' c)), ?_, ?_, ?_⟩
    · intro c
      refine Fin.cases ?_ (fun c => ?_) c
      · simpa using ha
      · simpa using S.IntV_proj hΓ ha (hv'I c)
    · intro c c'
      refine Fin.cases ?_ (fun c => ?_) c <;> refine Fin.cases ?_ (fun c' => ?_) c'
      · simpa using haa
      · simp only [Fin.cons_zero, Fin.cons_succ, S.hf_self_proj haa]
        rw [if_neg (Fin.succ_ne_zero c').symm]
      · simp only [Fin.cons_zero, Fin.cons_succ, S.hf_proj_self hΓ hH ha haa (hv'I c)]
        rw [if_neg (Fin.succ_ne_zero c)]
      · simp only [Fin.cons_succ, S.hf_proj_proj haa, Fin.succ_inj]
        exact hv'o c c'
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have : ∀ c, vecMulVec (Γ *ᵥ S.proj Γ a (v' c)) (S.cv (S.proj Γ a (v' c)) ᵥ* Γ)
          = vecMulVec (G *ᵥ v' c) (S.cv (v' c) ᵥ* G) := fun c => by
        rw [S.mulVec_proj, S.vecMul_proj hΓ hH ha (hv'I c)]
      rw [Finset.sum_congr rfl (fun c _ => this c), hv's, hG_def, Γp]
      abel
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
