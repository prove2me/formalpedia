-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.HeightGrowth.entry_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:41:40.454369+00:00
-- url     : https://prove2.me/submissions/b3fcd51a-2945-4ec3-a05a-702de35d23b8

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
import Theorems.hex_b4.hex_f0.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_exp_posLog
import Theorems.hex_fa.hex_f2.Thm_P2M_PositivityTheory_Rg_BcB_CG_HeightGrowth_posLog_nonneg__d40fe44870e4
import Theorems.hex_05.hex_b5.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_le_one_of_posLog_eq_zero
import Theorems.hex_eb.hex_53.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_le_exp_of_posLog_sq_le
import Theorems.hex_da.hex_8d.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_norm_cV_alg
import Theorems.hex_8f.hex_a6.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_norm_cW_alg
import Theorems.hex_14.hex_dd.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_exists_den
import Theorems.hex_c1.hex_4d.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_supp_fin
import Theorems.hex_92.hex_78.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_logSizeM_nonneg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ea.hex_b4.Thm_GlobalTheory_AdelicU_SelfDual_exists_den
import Theorems.hex_29.hex_81.Thm_GlobalTheory_HermDen_exists_den
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.CG.HeightGrowth
theorem _root_.solution {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (γ : GL (Fin n) E) (h : logSize (ratGL E n γ) ≤ R)
    (i j : Fin n) : (γ : Matrix (Fin n) (Fin n) E) i j ∈ Bx E R := by
  classical
  set A := (ratGL E n γ : Matrix (Fin n) (Fin n) (Ad E))
  set α := (γ : Matrix (Fin n) (Fin n) E) i j
  have hA : A i j = algebraMap E (Ad E) α := rfl
  have hM : logSizeM A ≤ R := le_trans (le_add_of_nonneg_right (logSizeM_nonneg _)) h
  set F : HeightOneSpectrum (𝓞 E) → ℝ := fun w => Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖)
  have hF0 : ∀ w, 0 ≤ F w := fun w => posLog_nonneg' _
  have hinf0 : ∀ v, Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (A p.1 p.2)‖ ^ 2) ≤ R := by
    intro v
    refine le_trans ?_ hM
    refine le_trans ?_ (le_add_of_nonneg_right (finsum_nonneg fun w => hF0 w))
    exact Finset.single_le_sum (f := fun v => Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (A p.1 p.2)‖ ^ 2))
      (fun _ _ => posLog_nonneg' _) (Finset.mem_univ v)
  refine ⟨fun v => ?_, ?_⟩
  · have h1 : ‖cV v (A i j)‖ ^ 2 ≤ ⨆ p : Fin n × Fin n, ‖cV v (A p.1 p.2)‖ ^ 2 :=
      le_ciSup (f := fun p : Fin n × Fin n => ‖cV v (A p.1 p.2)‖ ^ 2) (Set.finite_range _).bddAbove (i, j)
    have h2 := (Real.posLog_le_posLog (sq_nonneg _) h1).trans (hinf0 v)
    rw [hA, norm_cV_alg] at h2
    exact le_exp_of_posLog_sq_le (AbsoluteValue.nonneg _ _) hR h2
  · have hFfin := supp_fin A
    set S := hFfin.toFinset
    have hG : ∀ w, Real.posLog (NumberField.HeightOneSpectrum.adicAbv E w α) ≤ F w := by
      intro w
      have h1 : ‖cW w (A i j)‖ ≤ ⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖ :=
        le_ciSup (f := fun p : Fin n × Fin n => ‖cW w (A p.1 p.2)‖) (Set.finite_range _).bddAbove (i, j)
      rw [hA, norm_cW_alg] at h1
      exact Real.posLog_le_posLog (AbsoluteValue.nonneg _ _) h1
    have hS : ∀ w ∉ S, NumberField.HeightOneSpectrum.adicAbv E w α ≤ 1 := by
      intro w hw
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hw
      refine le_one_of_posLog_eq_zero (AbsoluteValue.nonneg _ _) (le_antisymm ?_ (posLog_nonneg' _))
      exact (hG w).trans hw.le
    obtain ⟨m, hm, hmle, z, hz⟩ := exists_den α S hS
    refine ⟨m, hm, hmle.trans ?_, z, hz⟩
    have e1 : ∏ w ∈ S, max 1 (NumberField.HeightOneSpectrum.adicAbv E w α) =
        Real.exp (∑ w ∈ S, Real.posLog (NumberField.HeightOneSpectrum.adicAbv E w α)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun w _ => (exp_posLog (AbsoluteValue.nonneg _ _)).symm
    rw [e1, Real.exp_le_exp]
    have e2 : ∑ᶠ w, F w = ∑ w ∈ S, F w := finsum_eq_sum F hFfin
    calc ∑ w ∈ S, Real.posLog (NumberField.HeightOneSpectrum.adicAbv E w α) ≤ ∑ w ∈ S, F w :=
          Finset.sum_le_sum fun w _ => hG w
      _ = ∑ᶠ w, F w := e2.symm
      _ ≤ logSizeM A := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => posLog_nonneg' _)
      _ ≤ R := hM
end PositivityTheory.Rg.BcB.CG.HeightGrowth
