-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:58:32.187063+00:00
-- url     : https://prove2.me/submissions/7077fec1-1373-4cc5-bd4f-b474112dbfc6

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Theorems.hex_ee.hex_c7.Thm_GlobalTheory_K5_QRoot_decomp
import Theorems.hex_81.hex_14.Thm_P2M_GlobalTheory_K5_QRoot_eval__sum_eq_c7357ad5a4c0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution (x : O0 p) : ∃ c : ℕ → O0 p, x = ∑ j ∈ Finset.range (p ^ n), vO p n (c j) * qO p ^ j := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective (pI p) (Lau p) x
  refine ⟨fun j => AdicCompletion.mk (pI p) (Lau p) (seqD p n j s), AdicCompletion.ext_evalₐ fun k => ?_⟩
  rw [evalₐ_sum_eq p n _ k (fun j => dL p n j (s.1 k)) (fun j => by rw [AdicCompletion.evalₐ_mk]; rfl),
    AdicCompletion.evalₐ_mk, ← decomp]
end GlobalTheory.K5.QRoot
