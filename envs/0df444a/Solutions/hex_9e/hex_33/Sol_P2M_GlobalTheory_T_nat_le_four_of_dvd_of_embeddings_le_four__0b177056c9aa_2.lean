-- Prove2me | solution 2 for P2M_GlobalTheory_T_nat_le_four_of_dvd_of_embeddings_le_four__0b177056c9aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:56:22.286261+00:00
-- url     : https://prove2.me/submissions/3103fbd1-7288-4b0d-a93a-2271789e3e27

import Mathlib
import Definitions.hex_1b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatLeFourOfDvdOfEmbeddingsLeFour
import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_7b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatLeFourOfDvdOfEmbeddingsLeFourStatement
import Theorems.hex_49.hex_e3.Thm_GlobalTheory_nat_le_four_of_dvd_of_embeddings_le_four


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (y : F) (m : ℕ) (r : 𝓞 F), y ≠ 0 → y = m * r →
    (∀ φ : F →+* ℂ, ‖φ y‖ ≤ 4) → m ≤ 4 := by
  first | exact @GlobalTheory.nat_le_four_of_dvd_of_embeddings_le_four | exact GlobalTheory.nat_le_four_of_dvd_of_embeddings_le_four | (intros; apply GlobalTheory.nat_le_four_of_dvd_of_embeddings_le_four <;> assumption)
end _root_.GlobalTheory.T
