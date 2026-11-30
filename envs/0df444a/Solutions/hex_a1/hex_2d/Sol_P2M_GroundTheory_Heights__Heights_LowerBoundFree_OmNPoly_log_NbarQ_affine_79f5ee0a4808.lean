-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_NbarQ_affine_79f5ee0a4808
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:10.056991+00:00
-- url     : https://prove2.me/submissions/efa91044-2556-4f5e-bdd8-249667d6e2b9

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
import Theorems.hex_9e.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_lin_fd9d29ffcaa4
import Theorems.hex_a6.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_hermOfFun_6141d2a3b3cc
import Theorems.hex_93.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_orbitRep_ne_073d12fbd361
import Theorems.hex_43.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_hermOfFun_h_orbitRep_0acaad45868d
import Theorems.hex_54.hex_21.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_vertFactor_nonneg_b28b188290d3
import Theorems.hex_2b.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRep_h_a567715cdacf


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
open GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
theorem _root_.solution (X : ComponentSetting D O Lt) (B : ℕ) (t : ℝ) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    ∃ U V : ℝ, (∀ q : ℕ, 1 ≤ q → Real.log ((X.NbarQ B 1 q t).h z) = q * U + V) ∧
      Real.log ((muReg X.H X.S B t).h z) = U := by
  have hz' := hz.1
  have hw := orbitRep_ne hz'
  have hE : 0 < X.S.ref.h (orbitRep z) * Real.exp (X.S.regWeight t (X.M.proj (orbitRep z))) :=
    mul_pos (X.S.ref.pos _ hw) (Real.exp_pos _)
  have hA : 0 < D.A'.h (orbitRep z) := D.A'.pos _ hw
  have hV : 0 ≤ ∏ p' ∈ D.SB B, D.vertFactor p' (orbitRep z) :=
    Finset.prod_nonneg fun p' _ => vertFactor_nonneg p' _
  have hreg : (X.S.regLine t).h (orbitRep z) =
      X.S.ref.h (orbitRep z) * Real.exp (X.S.regWeight t (X.M.proj (orbitRep z))) := by
    unfold LogLogRegularisationSetting.regLine
    exact hermOfFun_h_orbitRep _ _ hw hE
  obtain ⟨Ew, hEw⟩ : ∃ x, x = X.S.ref.h (orbitRep z) * Real.exp (X.S.regWeight t (X.M.proj (orbitRep z))) :=
    ⟨_, rfl⟩
  obtain ⟨Vw, hVw⟩ : ∃ x, x = ∏ p' ∈ D.SB B, D.vertFactor p' (orbitRep z) := ⟨_, rfl⟩
  have hN : ∀ q : ℕ, Real.log ((X.NbarQ B 1 q t).h z) =
      q * Real.log (refNorm (muTwDeg X.H B) z) + Real.log (refNorm D.a' z) +
        Real.log ((Ew * Vw) ^ q * D.A'.h (orbitRep z) /
          refNorm ((q : ℤ) • muTwDeg X.H B + ((1 : ℕ) : ℤ) • D.a') (orbitRep z)) := by
    intro q
    unfold ComponentSetting.NbarQ
    rw [smoothRep_h _ hz, log_hermOfFun _ _ hz']
    beta_reduce
    rw [log_refNorm_lin _ _ _ _ hz', ← hEw, ← hVw, mul_pow, pow_one, Nat.cast_one, one_mul]
  have hM : Real.log ((muReg X.H X.S B t).h z) = Real.log (refNorm (muTwDeg X.H B) z) +
      Real.log (Ew * Vw / refNorm (muTwDeg X.H B) (orbitRep z)) := by
    unfold muReg
    rw [smoothRep_h _ hz, log_hermOfFun _ _ hz']
    beta_reduce
    rw [hreg, ← hEw, ← hVw]
  have hLRw : ∀ q : ℕ, Real.log (refNorm ((q : ℤ) • muTwDeg X.H B + ((1 : ℕ) : ℤ) • D.a') (orbitRep z)) =
      q * Real.log (refNorm (muTwDeg X.H B) (orbitRep z)) + Real.log (refNorm D.a' (orbitRep z)) := fun q => by
    rw [log_refNorm_lin _ _ _ _ hw, Nat.cast_one, one_mul]
  have hEV : 0 ≤ Ew * Vw := by
    rw [hEw, hVw]
    exact mul_nonneg hE.le hV
  rcases hEV.eq_or_lt with h0 | hpos
  · refine ⟨Real.log (refNorm (muTwDeg X.H B) z), Real.log (refNorm D.a' z), fun q hq => ?_, ?_⟩
    · rw [hN q, ← h0, zero_pow (by omega : q ≠ 0), zero_mul, zero_div, Real.log_zero, add_zero]
    · rw [hM, ← h0, zero_div, Real.log_zero, add_zero]
  · refine ⟨Real.log (refNorm (muTwDeg X.H B) z) + Real.log (Ew * Vw) -
        Real.log (refNorm (muTwDeg X.H B) (orbitRep z)),
      Real.log (refNorm D.a' z) + Real.log (D.A'.h (orbitRep z)) - Real.log (refNorm D.a' (orbitRep z)),
      fun q hq => ?_, ?_⟩
    · rw [hN q, Real.log_div (mul_pos (pow_pos hpos q) hA).ne' (refNorm_pos _ hw).ne',
        Real.log_mul (pow_pos hpos q).ne' hA.ne', Real.log_pow, hLRw q]
      ring
    · rw [hM, Real.log_div hpos.ne' (refNorm_pos _ hw).ne']
      ring
end GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
