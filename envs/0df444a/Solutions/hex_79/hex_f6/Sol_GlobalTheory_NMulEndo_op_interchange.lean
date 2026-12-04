-- Prove2me | solution 1 for GlobalTheory.NMulEndo.op_interchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:03.940204+00:00
-- url     : https://prove2.me/submissions/3dd01c7d-34d3-4c19-ad1e-476dd4864a0d

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_5d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLaw
import Theorems.hex_85.hex_32.Thm_GlobalTheory_NMulEndo_constantCoeff_op
import Theorems.hex_f2.hex_ba.Thm_GlobalTheory_NMulEndo_op_comm
import Theorems.hex_bd.hex_e6.Thm_GlobalTheory_NMulEndo_op_assoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMulEndo
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.NMulEndo
theorem _root_.solution {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (hμ : IsLaw μ) {τ : Type}
    {a b c e : Fin d → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hc : ∀ i, constantCoeff (c i) = 0)
    (he : ∀ i, constantCoeff (e i) = 0) :
    op μ (op μ a b) (op μ c e) = op μ (op μ a c) (op μ b e) := by
  rw [op_assoc hμ ha hb (constantCoeff_op μ hμ.const hc he), ← op_assoc hμ hb hc he,
    op_comm hμ hc hb, op_assoc hμ hc hb he,
    ← op_assoc hμ ha hc (constantCoeff_op μ hμ.const hb he)]
end GlobalTheory.NMulEndo
