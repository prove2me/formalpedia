-- Prove2me | solution 1 for GlobalTheory.RadicalOrb.twist_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:52:22.177877+00:00
-- url     : https://prove2.me/submissions/f75364b6-51f2-4f57-9adc-de447f49a56f

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_24.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegralsStatement
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegrals
import Theorems.hex_8f.hex_7c.Thm_GlobalTheory_RadicalOrb_mul_mul_eq_zero
import Theorems.hex_0b.hex_9b.Thm_GlobalTheory_RadicalOrb_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.RadicalOrb
variable {k : Type} [Field k] {r : ℕ}
namespace GlobalTheory.RadicalOrb
theorem _root_.solution {ε : Matrix (Fin r) (Fin r) k} (hε : ε * ε = ε) {N : Subgroup (GL (Fin r) k)}
    (hN : ∀ g, g ∈ N ↔ ε * (g.1 - 1) * (1 - ε) = g.1 - 1) {s : GL (Fin r) k} (hs : s.1 * ε = ε * s.1)
    {n : GL (Fin r) k} (hn : n ∈ N) :
    (s⁻¹ * n⁻¹ * s * n).1 - 1 = (n.1 - 1) - s⁻¹.1 * (n.1 - 1) * s.1 := by
  have hX := (hN n).1 hn
  have h := mul_mul_eq_zero hε hX hX hs
  have hss : s⁻¹.1 * s.1 = 1 := Units.inv_mul s
  rw [Units.val_mul, Units.val_mul, Units.val_mul, inv_val hε hN hn]
  calc s⁻¹.1 * (1 - (n.1 - 1)) * s.1 * n.1 - 1
      = (s⁻¹.1 * s.1 - 1) + (s⁻¹.1 * s.1) * (n.1 - 1) - s⁻¹.1 * (n.1 - 1) * s.1
          - s⁻¹.1 * ((n.1 - 1) * s.1 * (n.1 - 1)) := by noncomm_ring
    _ = _ := by rw [hss, h]; noncomm_ring
end GlobalTheory.RadicalOrb
