-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_PrCx_D__D__9b452f3d3cf1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:04:38.784563+00:00
-- url     : https://prove2.me/submissions/03557a73-2828-4de5-b330-27d552eed6ec

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
import Theorems.hex_4f.hex_6b.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_be18aeb2bb6b
import Theorems.hex_48.hex_ee.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_6a8555a713b5
import Theorems.hex_f4.hex_48.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_2d1ac5459469
import Theorems.hex_1f.hex_1c.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7
import Theorems.hex_49.hex_d5.Thm_P2M_GlobalTheory_EtC_PrCx_D__single_69f88ebd0b53
import Theorems.hex_2f.hex_fb.Thm_P2M_GlobalTheory_EtC_PrCx_D__single_aaaa0f308ac0
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrCx
open SimplexCategory Finsupp
variable {N : ℕ}
namespace GlobalTheory.EtC.PrCx
theorem _root_.solution (c : Pr N →₀ ℤ) : D₁ N (D₂ N c) = D₂ N (D₁ N c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single z c =>
    rw [D₁_single, D₂_single, map_zsmul, map_zsmul]
    congr 1
    obtain ⟨p, r, a, b⟩ := z
    rcases p with _ | p <;> rcases r with _ | r
    · simp [d₁_zero, d₂_zero]
    · simp [d₁_zero, d₂_succ, map_sum, D₁_single]
    · simp [d₂_zero, d₁_succ, map_sum, D₂_single]
    · simp only [d₁_succ, d₂_succ, map_sum, D₁_single, D₂_single, Finset.smul_sum, smul_single, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
end GlobalTheory.EtC.PrCx
