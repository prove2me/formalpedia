-- Prove2me | solution 1 for GlobalTheory.GLq.GalSer.hasLabel_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:02:44.878868+00:00
-- url     : https://prove2.me/submissions/a04fe0a0-3ce8-46b3-a4d5-625f59d155ae

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_ff.hex_62.Thm_GlobalTheory_GLq_GalSer_Rel_unique
import Theorems.hex_aa.hex_d4.Thm_GlobalTheory_GLq_GalSer_list_map
import Theorems.hex_0a.hex_d1.Thm_GlobalTheory_Adopt_complexFieldAut_acts_harishChandra_characters
import Theorems.hex_7e.hex_e1.Thm_GlobalTheory_T_complexFieldAut_acts_harishChandra_characters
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
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.GalSer
theorem _root_.solution (L : LabelDatum g) (τ : ℂ ≃+* ℂ) {n : ℕ} {χ : Gn g n → ℂ} {f f' : (ZMod g)[X]}
    (hr : Rel L τ f f') (h : HasLabel L χ f) : HasLabel L (τ ∘ χ) f' := by
  obtain ⟨Q, hQ, hd, rfl, hip⟩ := h
  obtain ⟨Q', h1, h2, -, h4⟩ := list_map L τ Q hQ
  refine ⟨Q', h1, ?_, hr.unique h4, ?_⟩
  · rw [h2, ← hd, degL, degL, List.map_map]
    rfl
  · rw [h2, (GlobalTheory.T.complexFieldAut_acts_harishChandra_characters g τ).2.1, ((GlobalTheory.T.complexFieldAut_acts_harishChandra_characters g τ).1 _ χ).2.2]
    exact fun h => hip ((map_eq_zero τ).1 h)
end GlobalTheory.GLq.GalSer
