-- Prove2me | solution 1 for GlobalTheory.ReframeVert.reframe_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:13:43.633903+00:00
-- url     : https://prove2.me/submissions/f9a95744-5479-47aa-a351-601793315015

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Theorems.hex_e6.hex_fc.Thm_GlobalTheory_ReframeVert_differentiableAt_inv_apply
import Theorems.hex_53.hex_c2.Thm_GlobalTheory_ReframeVert_differentiableAt_den_apply
import Theorems.hex_6a.hex_25.Thm_GlobalTheory_SiegelAction_den_isUnit_of_isPeriodMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReframeVert
namespace GlobalTheory.ReframeVert
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ∀ P ∈ cov B g, DifferentiableAt ℂ (reframe τ γ) P ∧ ∀ a : Fin g, fderiv ℝ (reframe τ γ) P (vert E a) = ∑ c, (den γ (τ P.1))⁻¹ a c • vert E c := by
  intro E _ _ _ g B τ γ hτ hγ P hP
  have hb : P.1 ∈ B := hP.1
  have hN : ∀ i j, DifferentiableAt ℂ (fun y => (den γ (τ y))⁻¹ i j) P.1 :=
    differentiableAt_inv_apply (fun y => den γ (τ y)) P.1 (differentiableAt_den_apply B τ γ hτ hb)
      (GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap B τ γ hγ P.1 hb)
  have hD : DifferentiableAt ℂ (reframe τ γ) P := by
    have h2 : DifferentiableAt ℂ (fun Q : Pt E g => Q.2 ᵥ* (den γ (τ Q.1))⁻¹) P := by
      rw [differentiableAt_pi]
      intro c
      simp only [Matrix.vecMul, dotProduct]
      have hN' : ∀ i, DifferentiableAt ℂ (fun Q : Pt E g => (den γ (τ Q.1))⁻¹ i c) P :=
        fun i => (hN i c).comp P differentiableAt_fst
      have hs := DifferentiableAt.sum (u := Finset.univ) fun i _ =>
        (differentiableAt_pi.1 (differentiableAt_snd (𝕜 := ℂ) (p := P)) i).mul (hN' i)
      convert hs using 1
      funext Q
      simp [Finset.sum_apply]
    exact differentiableAt_fst.prodMk h2
  refine ⟨hD, fun a => ?_⟩
  set N := (den γ (τ P.1))⁻¹ with hNdef
  have hline : (fun t : ℝ => reframe τ γ (P + t • vert E a)) =
      fun t : ℝ => (P.1, P.2 ᵥ* N + t • (Pi.single a (1 : ℂ) ᵥ* N)) := by
    funext t
    ext d
    · simp [reframe, vert]
    · simp [reframe, vert, hNdef, Matrix.vecMul, dotProduct, Finset.sum_add_distrib, add_mul,
        Finset.smul_sum, mul_assoc, Pi.single_apply]
  have hder : HasLineDerivAt ℝ (reframe τ γ) ((0 : E), Pi.single a (1 : ℂ) ᵥ* N) P (vert E a) := by
    unfold HasLineDerivAt
    rw [hline]
    refine (hasDerivAt_const (0 : ℝ) P.1).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℂ) ᵥ* N)).const_add (P.2 ᵥ* N)
  rw [← (hD.restrictScalars ℝ).lineDeriv_eq_fderiv, hder.lineDeriv]
  ext d
  · simp [vert, Prod.fst_sum]
  · simp [vert, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
end GlobalTheory.ReframeVert
