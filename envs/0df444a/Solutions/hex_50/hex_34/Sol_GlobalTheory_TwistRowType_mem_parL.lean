-- Prove2me | solution 1 for GlobalTheory.TwistRowType.mem_parL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:48.72196+00:00
-- url     : https://prove2.me/submissions/63609f42-30a5-4fee-837e-a0984e57949e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
namespace GlobalTheory.TwistRowType
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (q kj n : ℕ) (x : Sp E (n + 0)) :
    x ∈ LocE.parL P q kj n 0 ↔
      ∀ i : Fin (n + 0), IntAt P (((q : E) ^ (if kj ≤ i.1 ∧ i.1 < n then (1 : ℤ) else 0))⁻¹ * x i) := by
  rw [LocE.parL, LocE.sclLat, Submodule.mem_comap, mem_stdAt]
  exact Iff.rfl
end GlobalTheory.TwistRowType
