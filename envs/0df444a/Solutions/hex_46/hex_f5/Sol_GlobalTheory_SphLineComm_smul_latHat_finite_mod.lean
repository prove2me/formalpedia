-- Prove2me | solution 1 for GlobalTheory.SphLineComm.smul_latHat_finite_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:02.454785+00:00
-- url     : https://prove2.me/submissions/1fffe7f5-90bb-4b87-83d8-29e1f84b3c51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitQuotientFiniteReps
import Theorems.hex_2b.hex_75.Thm_GlobalTheory_SphLineComm_atPl_mem_intAd
import Theorems.hex_84.hex_c7.Thm_GlobalTheory_SphLineComm_eq_atPl
import Theorems.hex_21.hex_77.Thm_GlobalTheory_SphLineComm_exists_int_gens
import Theorems.hex_5d.hex_d6.Thm_GlobalTheory_SphLineComm_latHat_decomp
import Theorems.hex_1f.hex_48.Thm_GlobalTheory_SphLineComm_fin_reps
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_f3.hex_fe.Thm_GlobalTheory_UnitaryTransvection_gen
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SphLineComm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (W : Spc F E d) (v : Pl F)
    (u : AF F), W.L.IsLattice E → evI F u = 0 → (∀ w : Pl F, w ≠ v → evFin F w u = 0) →
    evFin F v u ∈ v.adicCompletionIntegers F → ∀ m : ℕ, m ≠ 0 →
    ∃ S : Finset (Fin d → AE F E), (∀ s ∈ S, s ∈ latHat W) ∧
      ∀ z ∈ latHat W, ∃ s ∈ S, ∃ y ∈ latHat W, u • z - s = m • y := by
  intro F E _ _ _ _ _ d W v u hL hu hw hv m hm
  classical
  obtain ⟨r, g, hgL, hg⟩ := exists_int_gens W.L hL
  obtain ⟨R, hRO, hR⟩ := fin_reps v m hm
  have gen : ∀ β ∈ v.adicCompletionIntegers F, ∀ j, atPl v β • incV F (g j) ∈ latHat W := fun β hβ j =>
    AddSubgroup.subset_closure ⟨atPl v β, (atPl_mem_intAd v hβ).1, (atPl_mem_intAd v hβ).2, g j, hgL j, rfl⟩
  refine ⟨(Fintype.piFinset fun _ : Fin r => R).image (fun ρ => ∑ j, atPl v (ρ j) • incV F (g j)), ?_, ?_⟩
  · intro s hs
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hs
    exact AddSubgroup.sum_mem _ fun j _ => gen _ (hRO _ (Fintype.mem_piFinset.1 hρ j)) j
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := latHat_decomp W g hg hz
    have hβ : ∀ j, evFin F v (u * a j) ∈ v.adicCompletionIntegers F := fun j => by
      rw [map_mul]; exact mul_mem hv ((ha j).2 v)
    have hua : ∀ j, u * a j = atPl v (evFin F v (u * a j)) := fun j => by
      refine eq_atPl v _ ?_ fun w hw' => ?_
      · have e : evI F (u * a j) = evI F u * evI F (a j) :=
          map_mul (InfiniteAdeleRing.ringEquiv_mixedSpace F) u.1 (a j).1
        rw [e, hu, zero_mul]
      · rw [map_mul, hw w hw', zero_mul]
    choose ρ hρR γ hγ hsplit using fun j => hR _ (hβ j)
    refine ⟨∑ j, atPl v (ρ j) • incV F (g j), Finset.mem_image.2 ⟨ρ, Fintype.mem_piFinset.2 hρR, rfl⟩,
      ∑ j, atPl v (γ j) • incV F (g j), AddSubgroup.sum_mem _ fun j _ => gen _ (hγ j) j, ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, hua j, hsplit j, map_add, add_smul, add_sub_cancel_left, ← nsmul_eq_mul, map_nsmul, smul_assoc]
end GlobalTheory.SphLineComm
