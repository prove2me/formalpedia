-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_rhoMono_degree_f73329477af9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:00:19.062817+00:00
-- url     : https://prove2.me/submissions/1caa4012-f66e-4bbb-9cde-df91c5cfe372

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_bc.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuDegree
import Theorems.hex_6f.hex_73.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuDegree_sum_fin_ite_7f74a7ff87a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
theorem _root_.solution (j : ℕ) (hj : j ≤ N) :
    (rhoMono Ψ N).degree = dimN Ψ N j + (rhoBlock Ψ N j).degree := by
  simp only [Finsupp.degree_eq_sum, rhoMono, rhoBlock, Finsupp.coe_equivFunOnFinite_symm, dimN]
  have hpt : ∀ p : Ψ × Fin N, N - 1 - (p.2 : ℕ) =
      (if (p.2 : ℕ) < j then N - j else 0) +
        (if (p.2 : ℕ) < j then j - 1 - (p.2 : ℕ) else N - 1 - (p.2 : ℕ)) := by
    intro p
    have := p.2.isLt
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [sum_fin_ite N j hj, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuDegree
