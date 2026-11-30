-- Prove2me | solution 1 for GlobalTheory.FinWeil.RatTransl.wd_mem_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:22.527789+00:00
-- url     : https://prove2.me/submissions/546f76de-b801-4d7e-b507-b023fad8377b

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_8c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedStandardAdelicLatticePropertiesStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Theorems.hex_c0.hex_b0.Thm_GlobalTheory_FinWeil_RatTransl_hf_nsmul
import Theorems.hex_2b.hex_0b.Thm_GlobalTheory_FinWeil_RatTransl_differentiable_wd
import Theorems.hex_7e.hex_77.Thm_GlobalTheory_FinWeil_RatTransl_wd_wd_of_int
import Theorems.hex_e1.hex_cd.Thm_GlobalTheory_FinWeil_RatTransl_sd_std
import Theorems.hex_49.hex_50.Thm_GlobalTheory_FinWeil_RatTransl_pt_nsmul
import Theorems.hex_f8.hex_03.Thm_GlobalTheory_FinWeil_RatTransl_map_inc_nsmul
import Theorems.hex_4b.hex_be.Thm_GlobalTheory_T_completedStandardAdelicLattice_properties
import Theorems.hex_fc.hex_38.Thm_GlobalTheory_T_theta_space_selfDual_pair_at_most_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
open GlobalTheory GlobalTheory.FinWeil GlobalTheory.FinWeil.RatTransl
variable {D : D7} {T : Tor D} {N N' : ℕ}
namespace GlobalTheory.FinWeil.RatTransl
theorem _root_.solution : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' : ℕ) (z : Matrix (Fin N') (Fin N) D.host.E), ∀ F ∈ TT D (tor0 D cc δ) N N', Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ z) F ∈ TT D (tor0 D cc δ) N N' := by
  rintro D hg cc δ hc N N' z F ⟨hd, m, hm, hF⟩
  obtain ⟨h1, -, -, h4, -⟩ := GlobalTheory.T.completedStandardAdelicLattice_properties D hg cc δ hc N N'
  obtain ⟨-, -, hI, -⟩ := GlobalTheory.T.theta_space_selfDual_pair_at_most_line D hg cc δ hc N N' (La0 D (tor0 D cc δ) N N')
    (Or.inr ⟨_, _, sd_std D _, sd_std D _, rfl⟩)
  obtain ⟨n, hn, hz⟩ := h4 (z.map (inc D))
  rw [← map_inc_nsmul, h1, pt_nsmul] at hz
  refine ⟨differentiable_wd _ hd, n * m, Nat.mul_pos hn hm, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hI _ (AddSubgroup.nsmul_mem _ hx m) _ hz
  have h0 : Wd D (tor0 D cc δ) ((n * m) • x) F = F := by
    rw [mul_comm, mul_smul]
    exact hF _ (AddSubgroup.nsmul_mem _ hx n)
  funext w
  exact wd_wd_of_int h0 k (by rw [mul_smul, hf_nsmul, hk]) w
end GlobalTheory.FinWeil.RatTransl
