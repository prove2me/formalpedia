-- Prove2me | solution 1 for GlobalTheory.GLq.Label.label_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:01:32.164467+00:00
-- url     : https://prove2.me/submissions/1f1e6ba8-bfc8-4bee-bf0f-8025ab0a8a81

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansionStatement
import Definitions.hex_2b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLnStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_b8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZeroStatement
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackeyStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_92.hex_ed.Thm_GlobalTheory_T_exists_cuspidal_list_harishChandra_pairing_ne_zero
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Label
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.Label
theorem _root_.solution (L : LabelDatum g) (hg : 5 ≤ g) (hG : Green) {n : ℕ} (χ : Gn g n → ℂ)
    (hχ : IsIrr χ) : ∃ f, HasLabel L χ f := by
  obtain ⟨C, hC, hdC, hip⟩ := GlobalTheory.T.exists_cuspidal_list_harishChandra_pairing_ne_zero g n χ hχ
  have hex : ∀ c ∈ C, ∃ P, IsCuspOf L P c.2 := by
    intro c hc
    obtain ⟨τ, hτ, -, hall⟩ := hG g L c.1 (hC c hc).1
    obtain ⟨P, hP, he⟩ := hall c.2 (hC c hc)
    refine ⟨P, ?_⟩
    rw [he]
    exact (hτ P hP).1
  have hmap : (C.map fun c => (lab L c, c)).map Prod.snd = C := by
    rw [List.map_map]
    exact List.map_id'' (fun _ => rfl) C
  refine ⟨((C.map fun c => (lab L c, c)).map Prod.fst).prod, C.map fun c => (lab L c, c), ?_, ?_, rfl, ?_⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have hc' := hex c hc
    show IsCuspOf L (lab L c) c.2
    unfold lab
    rw [dif_pos hc']
    exact hc'.choose_spec
  · rw [hmap]
    exact hdC
  · rw [hmap]
    exact hip
end GlobalTheory.GLq.Label
