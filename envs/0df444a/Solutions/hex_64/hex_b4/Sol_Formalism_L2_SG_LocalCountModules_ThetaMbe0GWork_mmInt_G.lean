-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.mmInt_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:32:22.47712+00:00
-- url     : https://prove2.me/submissions/2773aa77-522c-4128-a36d-401870142ba6

import Definitions.hex_e7.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_MemSpanOfSharpG
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
import Theorems.hex_3e.hex_b6.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mem_O_of_comp
import Theorems.hex_2a.hex_9b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_comp_of_mem_R
import Theorems.hex_77.hex_43.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_zz_comp
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_09.hex_56.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_q_ne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_LocalModelPeriodLattices_algebraMap_mem_O
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution {g : SplitG M.L} {t : Term V M r} (hg : GoodG H g t) (hT : t.T ∈ 𝒪[F])
    (hTT : ∃ c : 𝒪[F], t.T - t.T' = (g.q : F) ^ 2 * c)
    (hR : ∀ a b, HermSp.ZZplusOf M (H.Zhat t.f t.f') t.T t.T' a b ∈ M.R) : MMInt H t := by
  have hq := q_ne g
  obtain ⟨c0, hc0⟩ := hTT
  have hqO : (g.q : F) ∈ 𝒪[F] := g.q.2
  have hR' := fun a b => (zz_comp hg.1 (H.Zhat t.f t.f') t.T t.T' a b) ▸ comp_of_mem_R hg.1 (hR a b)
  have ecj : ∀ x : E, g.e ((M.L.cj : E →+* E) x) = (g.e x).swap := g.e_cj
  have eal : ∀ x : F, g.e (algebraMap F E x) = (x, x) := fun x => by
    rw [AlgEquiv.commutes]; rfl
  have hgen : ∀ i j, H.h (H.MMfam t i) (H.MMfam t j) ∈ M.L.O := by
    intro i j
    have := congrFun (congrFun (gramH_eqG H hg) i) j
    change H.h (H.MMfam t i) (H.MMfam t j) = _ at this
    rw [this]
    rcases i with a | a <;> rcases j with b | b
    · simp only [gramG, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, cor]
      split_ifs
      · exact M.L.O.neg_mem (Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L ⟨t.T, hT⟩)
      · exact M.L.O.zero_mem
    · simp only [gramG, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      obtain ⟨-, A2, -⟩ := hR' b a
      obtain ⟨A1, -, -⟩ := hR' a b
      apply mem_O_of_comp g
      · by_cases h : a = Fin.last r ∧ b = Fin.last r
        · obtain ⟨rfl, rfl⟩ := h
          simp only [cor, and_self, if_true] at A2 ⊢
          simp only [map_mul, map_add, ecj, eal, Prod.fst_mul, Prod.fst_add, Prod.fst_swap]
          convert add_mem (neg_mem A2) (mul_mem hqO c0.2) using 1
          field_simp
          linear_combination hc0
        · have h' : ¬(b = Fin.last r ∧ a = Fin.last r) := fun h'' => h ⟨h''.2, h''.1⟩
          simp only [cor, h, h', if_false] at A2 ⊢
          simp only [map_mul, map_add, ecj, eal, Prod.fst_mul, Prod.fst_add, Prod.fst_swap, map_zero,
            Prod.fst_zero, add_zero]
          convert neg_mem A2 using 1
          field_simp
          ring
      · by_cases h : a = Fin.last r ∧ b = Fin.last r
        · obtain ⟨rfl, rfl⟩ := h
          simp only [cor, and_self, if_true] at A1 ⊢
          simp only [map_mul, map_add, ecj, eal, Prod.snd_mul, Prod.snd_add, Prod.snd_swap]
          convert A1 using 1
          field_simp
          ring
        · simp only [cor, h, if_false] at A1 ⊢
          simp only [map_mul, map_add, ecj, eal, Prod.snd_mul, Prod.snd_add, Prod.snd_swap, map_zero,
            Prod.snd_zero, add_zero]
          convert A1 using 1
          field_simp
          ring
    · simp only [gramG, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      obtain ⟨-, A2, -⟩ := hR' a b
      obtain ⟨A1, -, -⟩ := hR' b a
      apply mem_O_of_comp g
      · by_cases h : a = Fin.last r ∧ b = Fin.last r
        · obtain ⟨rfl, rfl⟩ := h
          simp only [cor, and_self, if_true] at A1 ⊢
          simp only [map_mul, map_add, eal, Prod.fst_mul, Prod.fst_add]
          convert A1 using 1
          field_simp
          ring
        · have h' : ¬(b = Fin.last r ∧ a = Fin.last r) := fun h'' => h ⟨h''.2, h''.1⟩
          simp only [cor, h, h', if_false] at A1 ⊢
          simp only [map_mul, map_add, eal, Prod.fst_mul, Prod.fst_add, map_zero, Prod.fst_zero, add_zero]
          convert A1 using 1
          field_simp
          ring
      · by_cases h : a = Fin.last r ∧ b = Fin.last r
        · obtain ⟨rfl, rfl⟩ := h
          simp only [cor, and_self, if_true] at A2 ⊢
          simp only [map_mul, map_add, eal, Prod.snd_mul, Prod.snd_add]
          convert add_mem (neg_mem A2) (mul_mem hqO c0.2) using 1
          field_simp
          linear_combination hc0
        · simp only [cor, h, if_false] at A2 ⊢
          simp only [map_mul, map_add, eal, Prod.snd_mul, Prod.snd_add, map_zero, Prod.snd_zero, add_zero]
          convert neg_mem A2 using 1
          field_simp
          ring
    · simp only [gramG, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      obtain ⟨-, -, c, A3⟩ := hR' b a
      obtain ⟨-, -, c', A3'⟩ := hR' a b
      apply mem_O_of_comp g
      · by_cases h : a = Fin.last r ∧ b = Fin.last r
        · obtain ⟨rfl, rfl⟩ := h
          simp only [cor, and_self, if_true] at A3 ⊢
          simp only [map_mul, map_add, map_sub, map_neg, ecj, eal, Prod.fst_mul, Prod.fst_add,
            Prod.fst_sub, Prod.fst_neg, Prod.fst_swap]
          convert neg_mem c.2 using 1
          field_simp at A3 ⊢
          first | linear_combination A3 | linear_combination -A3 | linear_combination (g.q : F) * A3 | linear_combination -(g.q : F) * A3
        · have h' : ¬(b = Fin.last r ∧ a = Fin.last r) := fun h'' => h ⟨h''.2, h''.1⟩
          simp only [cor, h, h', if_false] at A3 ⊢
          simp only [map_mul, map_add, map_sub, map_neg, ecj, eal, Prod.fst_mul, Prod.fst_add,
            Prod.fst_sub, Prod.fst_neg, Prod.fst_swap, map_zero, Prod.fst_zero, sub_zero]
          convert neg_mem c.2 using 1
          field_simp at A3 ⊢
          first | linear_combination A3 | linear_combination -A3 | linear_combination (g.q : F) * A3 | linear_combination -(g.q : F) * A3
      · by_cases h : a = Fin.last r ∧ b = Fin.last r
        · obtain ⟨rfl, rfl⟩ := h
          simp only [cor, and_self, if_true] at A3' ⊢
          simp only [map_mul, map_add, map_sub, map_neg, ecj, eal, Prod.snd_mul, Prod.snd_add,
            Prod.snd_sub, Prod.snd_neg, Prod.snd_swap]
          convert neg_mem c'.2 using 1
          field_simp at A3' ⊢
          first | linear_combination A3' | linear_combination -A3' | linear_combination (g.q : F) * A3' | linear_combination -(g.q : F) * A3'
        · simp only [cor, h, if_false] at A3' ⊢
          simp only [map_mul, map_add, map_sub, map_neg, ecj, eal, Prod.snd_mul, Prod.snd_add,
            Prod.snd_sub, Prod.snd_neg, Prod.snd_swap, map_zero, Prod.snd_zero, sub_zero]
          convert neg_mem c'.2 using 1
          field_simp at A3' ⊢
          first | linear_combination A3' | linear_combination -A3' | linear_combination (g.q : F) * A3' | linear_combination -(g.q : F) * A3'
  have h1 : ∀ i, ∀ m' ∈ MMo H t, H.h (H.MMfam t i) m' ∈ M.L.O := by
    intro i m' hm'
    unfold MMo at hm'
    induction hm' using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hgen i j
    | zero => rw [h_zero_right]; exact M.L.O.zero_mem
    | add x y _ _ hx hy => rw [h_add_right]; exact M.L.O.add_mem hx hy
    | smul a x _ hx =>
      rw [Subring.smul_def, h_smul_right]; exact M.L.O.mul_mem (cj_mem_O M.L a.2) hx
  intro m hm m' hm'
  unfold MMo at hm
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h1 i m' hm'
  | zero => rw [H.h_zero_left]; exact M.L.O.zero_mem
  | add x y _ _ hx hy => rw [H.h_add_left]; exact M.L.O.add_mem hx hy
  | smul a x _ hx => rw [Subring.smul_def, H.h_smul_left]; exact M.L.O.mul_mem a.2 hx
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
