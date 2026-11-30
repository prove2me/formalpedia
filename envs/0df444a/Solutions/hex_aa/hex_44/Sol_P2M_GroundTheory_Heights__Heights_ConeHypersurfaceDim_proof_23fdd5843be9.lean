-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeHypersurfaceDim_proof_23fdd5843be9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:41:26.0704+00:00
-- url     : https://prove2.me/submissions/2a1ff2ea-081e-4f6b-aef8-7ef10735ecbb

import Mathlib
import Definitions.hex_1d.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeHypersurfaceDim
import Definitions.hex_f5.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeProjHyperplaneDim
import Definitions.hex_30.hex_f7.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_Dimension
import Definitions.hex_64.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeHypersurfaceDim
import Theorems.hex_5d.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_ConeHypersurfaceDim_finite_of_rel_a55fa66cd0f2
import Theorems.hex_60.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_ConeHypersurfaceDim_le_of_add_one_le_fd0f38f86737
import Theorems.hex_75.hex_4e.Thm_GroundTheory_Arith_Toric_ringKrullDim_le_of_isIntegral
import Theorems.hex_15.hex_13.Thm_P2M_GroundTheory_Heights__Heights_ConeProjHyperplaneDim_cone_rel_fa3848bfc4a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsGoodProj segre)
open GroundTheory.Heights₂.Heights.ConeHypersurfaceDim
namespace GroundTheory.Heights₂.Heights.ConeHypersurfaceDim
theorem _root_.solution : ConeHypersurfaceDim.Statement := by
  intro n e P Ψ c hP hΨ hc
  classical
  set J := complexFibreIdeal P ⊔ Ideal.span {conePullback Ψ c}
  have hrad : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) =
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J.radical) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  rw [hrad]
  choose r hr H hH hrelP using fun i => ConeProjHyperplaneDim.cone_rel hP hΨ i
  have hfin := finite_of_rel J.radical (ConeProjHyperplaneDim.coneForm Ψ) r hr H hH
    (fun i => Ideal.radical_mono le_sup_left (hrelP i))
  set φ : MvPolynomial (Fin (e + 1)) ℂ →+* (MvPolynomial (Fin n) ℂ ⧸ J.radical) :=
    (Ideal.Quotient.mk J.radical).comp (aeval (ConeProjHyperplaneDim.coneForm Ψ)).toRingHom with hφ
  have hφc : φ c = 0 := by
    show Ideal.Quotient.mk J.radical (conePullback Ψ c) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.le_radical (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hker : ∀ a ∈ Ideal.span {c}, φ a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hφc, mul_zero]
  let ψ := Ideal.Quotient.lift (Ideal.span {c}) φ hker
  have hcomp : ψ.comp (Ideal.Quotient.mk (Ideal.span {c})) = φ :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply]
      exact Ideal.Quotient.lift_mk _ _ _
  have hψ : ψ.Finite := RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (Ideal.span {c}))
    (hcomp ▸ hfin)
  let := ψ.toAlgebra
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ ⧸ Ideal.span {c})
      (MvPolynomial (Fin n) ℂ ⧸ J.radical) := hψ
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ ⧸ Ideal.span {c})
      (MvPolynomial (Fin n) ℂ ⧸ J.radical) := Algebra.IsIntegral.of_finite _ _
  have hS : ringKrullDim (MvPolynomial (Fin (e + 1)) ℂ) = ((e + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  have hquot := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hc)
  calc ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J.radical)
      ≤ ringKrullDim (MvPolynomial (Fin (e + 1)) ℂ ⧸ Ideal.span {c}) :=
        GroundTheory.Arith.Toric.ringKrullDim_le_of_isIntegral
    _ ≤ ((e : ℕ) : WithBot ℕ∞) := le_of_add_one_le (hquot.trans_eq hS)
end GroundTheory.Heights₂.Heights.ConeHypersurfaceDim
