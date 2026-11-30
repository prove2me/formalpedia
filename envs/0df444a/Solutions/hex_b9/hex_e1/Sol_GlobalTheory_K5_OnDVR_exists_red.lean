-- Prove2me | solution 1 for GlobalTheory.K5.OnDVR.exists_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:09.940706+00:00
-- url     : https://prove2.me/submissions/b62c6c04-d32e-4aef-8e76-61194ed2342f

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.OnDVR
theorem _root_.solution : ∃ φ : O0 p →+* LaurentSeries (ZMod p),
    φ (qO p) = HahnSeries.single (1 : ℤ) (1 : ZMod p) ∧ φ p = 0 := by
  have hp : ((p : ℕ) : LaurentSeries (ZMod p)) = 0 := by
    rw [← map_natCast (HahnSeries.C : ZMod p →+* LaurentSeries (ZMod p))]
    simp
  have hker : ∀ a ∈ pI p, redLau p a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, hp, zero_mul]
  refine ⟨(Ideal.Quotient.lift (pI p) (redLau p) hker).comp
    (AdicCompletion.evalOneₐ (pI p)).toRingHom, ?_, by rw [map_natCast, hp]⟩
  have : AdicCompletion.evalOneₐ (pI p) (qO p) =
      Ideal.Quotient.mk (pI p) (HahnSeries.single (1 : ℤ) (1 : ℤ_[p])) :=
    (AdicCompletion.evalOneₐ (pI p)).commutes _
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this,
    Ideal.Quotient.lift_mk]
  ext i
  show PadicInt.toZMod ((HahnSeries.single (1 : ℤ) (1 : ℤ_[p])).coeff i) = _
  by_cases h : i = 1 <;> simp [h]
end GlobalTheory.K5.OnDVR
