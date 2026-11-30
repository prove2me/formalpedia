-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AmpleOfGenTwist_hyps_inhabited_42934dd83089
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:13.295977+00:00
-- url     : https://prove2.me/submissions/ba961b98-bfb0-4556-9404-eea2f2a67281

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Theorems.hex_ed.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_one_mem_locPart_c9730f40c03f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace AmpleOfGenTwist
theorem _root_.solution :
    IsMultiHomogIdeal (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2)))) ∧
      KH.GeneratedV ℚ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2)))) 0 := by
  refine ⟨⟨∅, by simp, by simp⟩, fun I => ⟨1, fun _ _ => 1, fun _ => 1, fun _ => ⟨?_, ?_⟩, fun _ => ?_, ?_⟩⟩
  · intro J _
    exact one_mem_locPart _ _ rfl
  · show _ ∈ (LinearMap.ker _).restrictScalars ℚ
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    funext J
    obtain ⟨J, hJne, hJ⟩ := J
    have hJd : J default = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp only [Finset.univ_unique, Finset.sum_singleton] at hJ
      simp only [Fintype.card_fin]
      omega
    have hres : ∀ i : Fin 2, KH.cellRes ℚ (MRingOver ℚ (GlobalTheory (Fin 2)) ⧸ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2)))))
        (Function.update J default ((J default).erase i)) J 1 = 1 := by
      intro i
      have hle : KH.cellMon ℚ (Function.update J default ((J default).erase i)) ≤ KH.cellMon ℚ J := by
        apply Submonoid.closure_mono
        rintro f ⟨k, j, hj, rfl⟩
        refine ⟨k, j, ?_, rfl⟩
        cases k
        simp only [Function.update_self] at hj
        exact Finset.mem_of_mem_erase hj
      unfold KH.cellRes
      rw [dif_pos hle]
      have h1 : (1 : LocalizedModule (KH.cellMon ℚ (Function.update J default ((J default).erase i)))
          (MRingOver ℚ (GlobalTheory (Fin 2)) ⧸ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2)))))) =
          LocalizedModule.mkLinearMap _ _ 1 := by
        rw [OreLocalization.one_def]; try rfl
      rw [h1, IsLocalizedModule.liftOfLE_apply]
      rw [OreLocalization.one_def]; try rfl
    have hcond : ∀ i : Fin 2, (∀ l, (Function.update J default ((J default).erase i) l).Nonempty) ∧
        ∑ l, ((Function.update J default ((J default).erase i) l).card - 1) = 0 := by
      intro i
      refine ⟨fun l => ?_, ?_⟩
      · obtain rfl : l = default := Subsingleton.elim _ _
        rw [Function.update_self, hJd]
        fin_cases i <;> decide
      · simp only [Finset.univ_unique, Finset.sum_singleton]
        rw [Function.update_self, hJd]
        fin_cases i <;> decide
    show (KH.cechD ℚ (GlobalTheory (Fin 2)) (MRingOver ℚ (GlobalTheory (Fin 2)) ⧸ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2))))) 0
      (fun _ => 1)) ⟨J, hJne, hJ⟩ = 0
    rw [KH.cechD]
    erw [LinearMap.pi_apply]
    simp only [LinearMap.sum_apply, Finset.univ_unique, Finset.sum_singleton]
    have hc' : ∀ i : Fin 2, (∀ l, (Function.update J default ((J default).erase i) l).Nonempty) ∧
        (Function.update J default ((J default).erase i) default).card - 1 = 0 := fun i =>
      ⟨(hcond i).1, by simpa using (hcond i).2⟩
    rw [Finset.sum_congr hJd (fun _ _ => rfl), Fin.sum_univ_two]
    erw [dif_pos (hc' 0), dif_pos (hc' 1)]
    have hs0 : KH.faceSign J default (0 : Fin 2) = 1 := by
      simp [KH.faceSign, hJd]
    have hs1 : KH.faceSign J default (1 : Fin 2) = -1 := by
      simp [KH.faceSign, hJd]
      decide
    erw [hs0, hs1, one_smul ℤ, neg_smul, one_smul ℤ]
    change (KH.cellRes ℚ (MRingOver ℚ (GlobalTheory (Fin 2)) ⧸ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2)))))
        (Function.update J default ((J default).erase 0)) J) 1 +
      -((KH.cellRes ℚ (MRingOver ℚ (GlobalTheory (Fin 2)) ⧸ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2)))))
        (Function.update J default ((J default).erase 1)) J) 1) = 0
    rw [hres 0, hres 1, add_neg_cancel]
  · exact one_mem_locPart _ _ (by simp)
  · simp
end AmpleOfGenTwist
end GroundTheory.Heights₂.Heights.HilbertSamuel
