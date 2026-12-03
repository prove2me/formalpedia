-- Prove2me | solution 1 for GlobalTheory.EtC.PrCx.deg_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:04:27.445831+00:00
-- url     : https://prove2.me/submissions/9649dbc0-292d-4a34-b25b-1f68ad2afbf9

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
import Theorems.hex_4f.hex_6b.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_be18aeb2bb6b
import Theorems.hex_48.hex_ee.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_6a8555a713b5
import Theorems.hex_f4.hex_48.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_2d1ac5459469
import Theorems.hex_1f.hex_1c.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_ae10677e6be7
import Theorems.hex_4f.hex_11.Thm_GlobalTheory_EtC_PrCx_deg_iff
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
namespace GlobalTheory.EtC.PrCx
theorem _root_.solution {N : ℕ} (k : ℕ) (c : Pr N →₀ ℤ) (hc : Pr.Deg (k + 1) c) : Pr.Deg k (Pr.d N c) := by
  rw [deg_iff] at hc ⊢
  have key : ∀ z : Pr N, z.1 + z.2.1 = k + 1 →
      z.d₁ + (-1 : ℤ) ^ z.1 • z.d₂ ∈ supported ℤ ℤ {z : Pr N | z.1 + z.2.1 = k} := by
    rintro ⟨p, r, a, b⟩ hz
    simp only at hz
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rcases p with _ | p
      · simp [d₁_zero]
      · rw [d₁_succ]
        exact Submodule.sum_mem _ fun i _ => single_mem_supported ℤ _ (by simp; omega)
    · rcases r with _ | r
      · simp [d₂_zero]
      · rw [d₂_succ]
        exact Submodule.sum_mem _ fun j _ => single_mem_supported ℤ _ (by simp; omega)
  rw [Pr.d, linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (key z ((mem_supported _ _).1 hc hz))
end GlobalTheory.EtC.PrCx
