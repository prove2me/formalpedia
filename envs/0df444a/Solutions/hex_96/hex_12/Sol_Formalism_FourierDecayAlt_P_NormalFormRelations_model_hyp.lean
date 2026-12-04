-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.model_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:24:09.977154+00:00
-- url     : https://prove2.me/submissions/d6ebab0e-2037-4a99-ae7c-a49939856fbc

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_f1.hex_ae.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_central
import Theorems.hex_56.hex_2e.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_fns_sc
import Theorems.hex_66.hex_cd.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_kap_diag
import Theorems.hex_88.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_kap_central
import Theorems.hex_b8.hex_cd.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SS_central
import Theorems.hex_66.hex_0d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_kap
import Theorems.hex_34.hex_9f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_D
import Theorems.hex_f7.hex_59.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_BB_span
import Theorems.hex_0b.hex_f7.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_closure_BB
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_b3.hex_ef.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_diag
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap
import Theorems.hex_ff.hex_a2.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_Dbi_Drb
import Theorems.hex_90.hex_c9.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cD
import Theorems.hex_85.hex_d3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDb
import Theorems.hex_99.hex_7b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDbi
import Theorems.hex_62.hex_8c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDi
import Theorems.hex_c0.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDr
import Theorems.hex_22.hex_82.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrb
import Theorems.hex_dc.hex_24.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrbi
import Theorems.hex_7e.hex_da.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDri
import Theorems.hex_43.hex_74.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_clF
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_db.hex_58.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_comm_cl
import Theorems.hex_c3.hex_22.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_one
import Theorems.hex_1f.hex_45.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_star_facts
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dr_Dri
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_b8.hex_76.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_bi_189708a67289
import Theorems.hex_99.hex_c8.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_i_b966c50babe5
import Theorems.hex_29.hex_7c.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_bi_ff10c4ded450
import Theorems.hex_02.hex_fc.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_i_e9f2f11151ee
import Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
import Theorems.hex_2d.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_b_49eb7baf2e25
import Theorems.hex_56.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_bi_52420d90a496
import Theorems.hex_16.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_i_15c4c5409a38


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hHB : JDHatBdd) (hTT : 0 ≤ P.TT) (hM : MA.IsModelLevel P (MA.DQ P) L) (hS : IsStarLevel L)
    (l0 : ℕ) : NFHypA L (MA.startM P (MA.DQ P) l0) (BB P L) (MA.kap P (MA.DQ P)).range := by
  have gen : ∀ {x}, x ∈ MA.bddSet P L → x ∈ BB P L := fun h => Algebra.subset_adjoin h
  have mζi : L.ζi ∈ BB P L := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have mζbi : L.ζbi ∈ BB P L := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have mDD : L.D * L.Dbi ∈ BB P L := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have mDbD : L.Db * L.Di ∈ BB P L := gen (Or.inl (Or.inl (Or.inl (by simp))))
  have mk : ∀ g, MA.kap P (MA.DQ P) g ∈ BB P L := fun g => gen (Or.inl (Or.inl (Or.inr ⟨g, rfl⟩)))
  obtain ⟨s1, s2, -⟩ := star_facts hS
  obtain ⟨d1, d2⟩ := model_star_D hM
  have s2' : star L.ζbi = L.ζi := by rw [← s2, star_star]
  have d1' : star L.Drb = L.Dr := by rw [← d1, star_star]
  have d2' : star L.Drbi = L.Dri := by rw [← d2, star_star]
  have sD : star L.D = L.Db := by
    rw [LevelData.D, star_mul, hS.1, d1, LevelData.Db, (cl_comm L (cζb L) (cDrb L)).eq]
  have sDi : star L.Di = L.Dbi := by
    rw [LevelData.Di, star_mul, s2, d2, LevelData.Dbi, (cl_comm L (cDrbi L) (cζbi L)).eq]
  have sDb : star L.Db = L.D := by rw [← sD, star_star]
  have sDbi : star L.Dbi = L.Di := by rw [← sDi, star_star]
  have hfn : ∀ b ∈ BB P L, ∀ f ∈ L.fns, Commute b f := by
    intro b hb f hf
    obtain ⟨w, hw⟩ := fns_sc hM hf
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb fun x hx => ?_).symm
    have cf := clF L hf
    rcases hx with (((hx | ⟨g, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact cl_comm L cf (cζi L)
      · exact cl_comm L cf (cζbi L)
      · exact cl_comm L cf (Subring.mul_mem _ (cD L) (cDbi L))
      · exact cl_comm L cf (Subring.mul_mem _ (cDb L) (cDi L))
    · rw [hw]; exact (sc_central w _ (kap_central g)).symm
    · refine (cl_comm L cf (Subring.mul_mem _ (cDrb L) (cDri L))).mul_right ?_
      rw [hw]; exact (sc_central w _ (SS_central i)).symm
    · show Commute f (star (L.Drb * L.Dri * MA.SS P (MA.DQ P) i))
      rw [star_mul, star_mul, d2, d1']
      refine Commute.mul_right ?_ (cl_comm L cf (Subring.mul_mem _ (cDrbi L) (cDr L)))
      rw [hw]
      refine (sc_central w _ fun a b => ?_).symm
      obtain ⟨z, hz⟩ := SS_central (P := P) i b a
      exact ⟨star z, by rw [Matrix.star_apply, hz, algebraMap_star_comm]⟩
  refine ⟨fun b hb => ?_, ?_, ?_, hfn, mζi, mζbi, mDD, mDbD, fun Y => ⟨_, rfl⟩, fun Y => ⟨_, rfl⟩, fun Y => ?_, ?_,
    fun X hX b hb => ?_⟩
  · induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (((hx | ⟨g, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [s2]; exact mζbi
        · rw [s2']; exact mζi
        · rw [star_mul, sD, sDbi, (cl_comm L (cDi L) (cDb L)).eq]; exact mDbD
        · rw [star_mul, sDi, sDb, (cl_comm L (cDbi L) (cD L)).eq]; exact mDD
      · rw [star_kap]; exact mk _
      · exact gen (Or.inr ⟨i, hi, rfl⟩)
      · show star (star (L.Drb * L.Dri * MA.SS P (MA.DQ P) i)) ∈ _
        rw [star_star]; exact gen (Or.inl (Or.inr ⟨i, hi, rfl⟩))
    | algebraMap c => rw [← algebraMap_star_comm]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [star_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [star_mul]; exact Subalgebra.mul_mem _ hy hx
  · rintro b ⟨g, rfl⟩
    exact ⟨star g, (star_kap g).symm⟩
  · rintro b ⟨g, rfl⟩
    exact mk g
  · have hz := hM.2.2.2.2.2.2.1
    have hzbi := hM.2.2.2.2.2.2.2.2.2.1
    show MA.eeA P (MA.DQ P) Y ∈ _
    rw [MA.eeA, ← hz, ← hzbi, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun j hj => ?_
    have e1 : L.D * L.Dbi * (L.Drb * L.Dri) = L.ζ * L.ζbi := by
      rw [mul_assoc, ← mul_assoc L.Dbi, Dbi_Drb, LevelData.D, (cl_comm L (cDr L) (cζ L)).eq,
        (cl_comm L (cζbi L) (cDri L)).eq, mul_assoc, ← mul_assoc L.Dr, Dr_Dri, one_mul]
    rw [← mul_assoc, ← (comm_cl L (hfn _ (mk _)) (Subring.mul_mem _ (cζ L) (cζbi L))).eq, ← e1, mul_assoc,
      mul_assoc (L.D * L.Dbi)]
    exact Subalgebra.mul_mem _ (mk _) (Subalgebra.mul_mem _ mDD (gen (Or.inl (Or.inr ⟨j, Finset.mem_Icc.1 hj, rfl⟩))))
  · rintro b ⟨g, rfl⟩
    rw [hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    show MA.kap P (MA.DQ P) g * MA.nabsA P (MA.DQ P) = MA.nabsA P (MA.DQ P) * MA.kap P (MA.DQ P) g
    rw [kap_diag, MA.nabsA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext π
    exact Algebra.commutes _ _
  · have hb' := BB_span hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem b hb =>
      refine Submodule.span_le.2 ?_ (hHB P L hTT hM X hX b hb)
      rintro x ⟨b', hb', X', hX', rfl⟩
      have := nfs_one (L := L) (P := 1) (closure_BB hb') hX'
      rwa [mul_one] at this
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
end Formalism.FourierDecayAlt.P.NormalFormRelations
