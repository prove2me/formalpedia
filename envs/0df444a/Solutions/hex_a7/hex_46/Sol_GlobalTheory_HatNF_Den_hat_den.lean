-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.hat_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:13:17.93794+00:00
-- url     : https://prove2.me/submissions/b0bb8ec0-14bd-4312-8a11-7305ac2b16c4

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_89.hex_16.Thm_GlobalTheory_HatNF_Den_comm_fm
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_b7.hex_4f.Thm_GlobalTheory_HatNF_Den_mDi
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_HatNF_Den_Ahat_Di
import Theorems.hex_34.hex_7f.Thm_GlobalTheory_HatNF_Den_raising_mul_D_inv
import Theorems.hex_41.hex_83.Thm_GlobalTheory_HatNF_Den_v_Di
import Theorems.hex_8e.hex_7c.Thm_GlobalTheory_HatNF_Den_mgI
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_HatNF_Den_hats_gI
import Theorems.hex_88.hex_1e.Thm_GlobalTheory_HatNF_Den_mem_D
import Theorems.hex_e5.hex_e8.Thm_GlobalTheory_HatNF_Den_mem_G
import Theorems.hex_0b.hex_23.Thm_GlobalTheory_HatNF_Den_Di_mul_hatLetter_mem_normalFormSpan
import Theorems.hex_4f.hex_8f.Thm_GlobalTheory_HatNF_Den_bset_comm
import Theorems.hex_a2.hex_e7.Thm_GlobalTheory_HatNF_Den_bset_star
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_e0.hex_42.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_G
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
namespace GlobalTheory.HatNF.Den
theorem _root_.solution : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → (∀ X ∈ hats d.L, X * d.L.Di ∈ nfSpan d (hats d.L) 1 0 1 ∧ X * TL.gI d.L ∈ nfSpan d (hats d.L) 0 1 1) ∧ (∀ b ∈ bmon d, (∀ f ∈ d.L.fns, Commute b f) ∧ Commute b d.L.Di ∧ Commute b (TL.gI d.L) ∧ star b ∈ bmon d) ∧ Commute d.L.Di (TL.gI d.L) := by
  intro P A _ _ _ _ d H
  have hbf : ∀ b ∈ bmon d, ∀ f ∈ d.L.fns, Commute b f := by
    intro b hb f hf
    have hb' : b ∈ Submonoid.closure (bset d) := hb
    clear hb
    induction hb' using Submonoid.closure_induction with
    | mem x hx => exact bset_comm d H hx hf
    | one => exact Commute.one_left f
    | mul x y _ _ hx hy => exact hx.mul_left hy
  have hA : ∀ Y, d.L.Ahat Y ∈ hats d.L := fun Y => by simp [hats]
  have hR0 : ∀ Y, d.L.R0 Y ∈ hats d.L := fun Y => by simp [hats]
  have hAv : ∀ Y, d.L.Ahatv Y ∈ hats d.L := fun Y => by simp [hats]
  have hR0v : ∀ Y, d.L.R0v Y ∈ hats d.L := fun Y => by simp [hats]
  have hbm : d.L.Db * d.L.Di * d.L.ζbi ∈ bmon d :=
    mul_mem (Submonoid.subset_closure (by simp [bset])) (Submonoid.subset_closure (by simp [bset]))
  refine ⟨?_, ?_, fm_comm d.L (mDi d.L) (mgI d.L)⟩
  · intro X hX
    have hX' := hX
    rcases hX' with ((⟨Y, rfl⟩ | ⟨Y, rfl⟩) | ⟨Y, rfl⟩) | ⟨Y, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [Ahat_Di d.L]; exact Di_mul_hatLetter_mem_normalFormSpan d (hA _)
      · rw [(hats_gI d.L Y).1]; exact mem_G d (hA _)
    · refine ⟨?_, ?_⟩
      · rw [raising_mul_D_inv d.L]
        exact Submodule.sub_mem _ (Di_mul_hatLetter_mem_normalFormSpan d (hR0 _)) (Submodule.smul_mem _ _ (mem_D d hbm (hA _)))
      · rw [(hats_gI d.L Y).2.1]; exact mem_G d (hR0 _)
    · refine ⟨?_, ?_⟩
      · rw [← (v_Di d.L Y).1.eq]; exact Di_mul_hatLetter_mem_normalFormSpan d hX
      · rw [(hats_gI d.L Y).2.2.1]; exact mem_G d (hAv _)
    · refine ⟨?_, ?_⟩
      · rw [← (v_Di d.L Y).2.eq]; exact Di_mul_hatLetter_mem_normalFormSpan d hX
      · rw [(hats_gI d.L Y).2.2.2]; exact mem_G d (hR0v _)
  · intro b hb
    have hf := hbf b hb
    refine ⟨hf, comm_fm d.L hf (mDi d.L), comm_fm d.L hf (mgI d.L), ?_⟩
    have hb' : b ∈ Submonoid.closure (bset d) := hb
    clear hf hb
    induction hb' using Submonoid.closure_induction with
    | mem x hx => exact Submonoid.subset_closure (bset_star d H hx)
    | one => rw [star_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [star_mul]; exact mul_mem hy hx
end GlobalTheory.HatNF.Den
