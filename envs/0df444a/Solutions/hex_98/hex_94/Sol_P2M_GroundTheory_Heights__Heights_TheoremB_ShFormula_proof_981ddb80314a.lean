-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_ShFormula_proof_981ddb80314a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:37:41.245039+00:00
-- url     : https://prove2.me/submissions/87b657cb-a19a-40af-8f68-c75bc756c32d

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c5.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AntisymmetrizeBlockVandermondeOf
import Definitions.hex_a6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShFormula
import Theorems.hex_ab.hex_39.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_blockPowerSum_apply_32a2673fe075
import Theorems.hex_d6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_blockPowerSum_mul_88fc28abe5c2
import Theorems.hex_e3.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_natCast_mul_2cd1416ac79e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace ShFormula
theorem _root_.solution : ShFormula.Statement := by
  classical
  intro d τ F Q _ _ hQ
  have hinner : ∀ k : ℕ,
      ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j),
          ∑ σ : Fin d.f, pderiv (τ, i) (RestTerms.blockPowerSum d.f d.N k σ * Q k σ) =
        ∑ σ : Fin d.f, RestTerms.blockPowerSum d.f d.N k σ *
            ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j), pderiv (τ, i) (Q k σ) +
          (k : XPoly d) * lowerPowerSum d (k - 1) τ * Q k τ := by
    intro k
    simp_rw [pderiv_mul, pderiv_blockPowerSum_apply, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq' univ τ, if_pos (Finset.mem_univ τ)]
    rw [add_comm, Finset.sum_comm]
    congr 1
    · simp_rw [Finset.mul_sum]
    · rw [lowerPowerSum, Finset.mul_sum, Finset.sum_mul]
  have hexp : ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j), pderiv (τ, i) F =
      ∑ k ∈ Icc 1 d.N, (∑ σ : Fin d.f, RestTerms.blockPowerSum d.f d.N k σ *
            ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j), pderiv (τ, i) (Q k σ) +
          (k : XPoly d) * lowerPowerSum d (k - 1) τ * Q k τ) := by
    rw [hQ]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => hinner k)
  unfold shiftFl
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  rw [map_add, map_sum,
    Finset.sum_eq_zero (fun σ _ => intFl_blockPowerSum_mul d k σ _ hk.1 hk.2), zero_add, mul_assoc,
    intFl_natCast_mul]
end ShFormula
end GroundTheory.Heights₂.Heights.TheoremB
