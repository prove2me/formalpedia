-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:58:34.816868+00:00
-- url     : https://prove2.me/submissions/041c8bfc-fac9-4eb9-81e7-dcc4711e220e

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Theorems.hex_b5.hex_dc.Thm_GlobalTheory_K5_QRoot_dL_sum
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
theorem _root_.solution (c : ℕ → O0 p) (h : ∑ j ∈ Finset.range (p ^ n), vO p n (c j) * qO p ^ j = 0) (j : ℕ) (hj : j < p ^ n) :
    c j = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro k
  choose y hy using fun j => Ideal.Quotient.mk_surjective (I := pI p ^ k) (AdicCompletion.evalₐ (pI p) k (c j))
  have h1 := evalₐ_sum_eq p n c k y (fun j => (hy j).symm)
  rw [h, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, GlobalTheory.K5.Basic.mem_pI_pow] at h1
  have h2 := dvd_dL p n k j _ h1
  rw [dL_sum p n y j hj] at h2
  rw [← hy j, map_zero, Ideal.Quotient.eq_zero_iff_mem, GlobalTheory.K5.Basic.mem_pI_pow]
  exact h2
end GlobalTheory.K5.QRoot
