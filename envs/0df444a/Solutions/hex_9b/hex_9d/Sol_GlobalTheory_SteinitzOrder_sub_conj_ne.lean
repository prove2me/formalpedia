-- Prove2me | solution 1 for GlobalTheory.SteinitzOrder.sub_conj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:11:05.434309+00:00
-- url     : https://prove2.me/submissions/ba860d92-e27f-40cc-b1b2-c4693b8a67c8

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SteinitzOrder
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
local notation "𝔽" => maximalRealSubfield E
local notation "cc" => IsCMField.complexConj E
namespace GlobalTheory.SteinitzOrder
theorem _root_.solution {θ : E} (hθ : θ ∉ 𝔽) : θ - cc θ ≠ 0 := fun h =>
  hθ ((IsCMField.complexConj_eq_self_iff E _).1 (sub_eq_zero.1 h).symm)
end GlobalTheory.SteinitzOrder
