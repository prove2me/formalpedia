-- Prove2me | solution 1 for GlobalTheory.NormSum.Inp.of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:17:24.472532+00:00
-- url     : https://prove2.me/submissions/bba53a3a-9617-4ce0-ad1f-8939ddeefe0c

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}
namespace GlobalTheory.NormSum
namespace Inp
theorem _root_.solution (hA : AdmD D) (hP : aux₃ D) (hM : GL3Theta.modelEx D)
    (hE : ∀ cc δ t0 N N' e0, StatementOddExactness D cc δ t0 N N' e0) : Inp D := by
  obtain ⟨⟨-, hg1, hperm, huni, hmu, hC, hPo⟩, htr, htwo, hjets, -, hsplit⟩ := hA
  obtain ⟨⟨hcurve, -, -, -, -, -, -, hgal, hgalEx, ht0, huse1, halg, hconj, hnrm, -, -, -, hbar⟩, -, h3, h4, hrep, -⟩ := hP
  exact ⟨hg1, hperm, huni, hmu, hcurve, hgal, hgalEx, ht0, huse1, halg, hconj, hnrm, hbar, h3, h4, hrep, hM, htr, htwo,
    hjets, hsplit, fun cc δ t0 N N' e0 h1 h2 he hv => hE cc δ t0 N N' e0 h1 h2 he hv hPo hg1 huni hmu hC h3 h4⟩
end Inp
end GlobalTheory.NormSum
