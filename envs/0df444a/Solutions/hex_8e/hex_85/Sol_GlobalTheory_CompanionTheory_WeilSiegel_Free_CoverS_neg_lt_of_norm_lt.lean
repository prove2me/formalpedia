-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS.neg_lt_of_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:41:26.446647+00:00
-- url     : https://prove2.me/submissions/9e42b6a7-c364-45be-892f-ac07ccc171ff

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqInv
import Definitions.hex_cb.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalCompactCoverByUnits
import Theorems.hex_af.hex_e0.Thm_GlobalTheory_NormFvFacts_absNorm_gt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU NumberField IsDedekindDomain
open scoped TensorProduct NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} {M : ℕ}
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
theorem _root_.solution {ϖ : Fv F v} (hϖ : ‖ϖ‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹) {x : ℝ} {j : ℤ} {k : ℕ}
    (e : x = ‖ϖ‖ ^ j) (hx : x < (Ideal.absNorm v.asIdeal : ℝ) ^ k) : -(k : ℤ) < j := by
  have hq := GlobalTheory.NormFvFacts.absNorm_gt_one F v
  rw [e, hϖ, inv_zpow', ← zpow_natCast] at hx
  have := (zpow_lt_zpow_iff_right₀ hq).1 hx
  omega
end GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
