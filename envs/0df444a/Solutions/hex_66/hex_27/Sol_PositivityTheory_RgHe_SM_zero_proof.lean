-- Prove2me | solution 1 for PositivityTheory.RgHe.SM.zero_proof
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:03:44.803745+00:00
-- url     : https://prove2.me/submissions/6c0cd12c-4bca-488e-a604-0ea34f6b211b

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundTwo
import Definitions.hex_5b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowth
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Mathlib
import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Theorems.hex_62.hex_d4.Thm_CompanionTheory_Lime_T3_analytic_estimates
import Theorems.hex_0b.hex_48.Thm_PositivityTheory_RgHe_SM_ap_of_mem
import Theorems.hex_18.hex_ff.Thm_PositivityTheory_RgHe_SM_continuous_embU
import Theorems.hex_53.hex_49.Thm_PositivityTheory_RgHe_SM_continuous_hs_um
import Theorems.hex_f4.hex_27.Thm_PositivityTheory_RgHe_SM_hs_emb
import Theorems.hex_72.hex_5e.Thm_PositivityTheory_RgHe_SM_span_adj
import Theorems.hex_eb.hex_c6.Thm_PositivityTheory_RgHe_SM_span_growth
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
private theorem portHelper78354f5a52ff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hs M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
end PositivityTheory.RgHe.SM
end
end


section
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
private theorem portHelpercadf3ae518f6 {m : ℕ} {ε : Fin m → Bool} (hm : 1 ≤ m) (g : UJ ε) : 1 ≤ hs (um g) := by
  have j : Fin m := ⟨0, hm⟩
  have h := congrArg (fun M => ‖M j j‖) (show (um g)ᴴ * Jm ε * um g = Jm ε from g.2)
  have h1 : ‖Jm ε j j‖ = 1 := by simp only [Jm, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  simp only [h1] at h
  have h2 : 1 ≤ ∑ i, ‖um g i j‖ ^ 2 := by
    rw [← h, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [Jm, Matrix.mul_diagonal, norm_mul, norm_mul, Matrix.conjTranspose_apply, norm_star]
    split_ifs <;> simp [sq]
  exact h2.trans (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun k => ‖um g i k‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j))
end PositivityTheory.RgHe.SM
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}

theorem solution : Zero := by
  intro n ε ε' e H _ _ _ π S E hF hn hS hU hD ν hν c L C hc hcb hzero T hT η b
  have := hν
  have hn1 : 1 ≤ n + 1 := by omega
  obtain ⟨hFc, CT, hCT0, hCT⟩ := span_growth hn1 hS hU L T hT η
  have hIntR := CompanionTheory.Lime.T3.analytic_estimates.2.2.1
  set a : ℝ := (n : ℝ) ^ 2 + 1 with ha
  set C' : ℝ := max C 0 with hC'
  have hcb' : ∀ h, ‖c h‖ ≤ C' * hs (um h) ^ (-(a + L)) := fun h =>
    (hcb h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (PositivityTheory.RgHe.SM.portHelper78354f5a52ff _) _))
  set K₀ : ℝ := C' * CT * 2 ^ L with hK₀
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hK₀0 : 0 ≤ K₀ := mul_nonneg (mul_nonneg hC'0 hCT0) (by positivity)

  have hX : ∀ h : UJ ε', ‖ap T (π (emb e (um h)) η)‖ ≤ CT * 2 ^ L * hs (um h) ^ L := fun h => by
    have h1 := hCT (embU hF h)
    have h2 : hs (um (embU hF h)) = hs (um h) + 1 := hs_emb (um h)
    have h3 : 1 ≤ hs (um h) := PositivityTheory.RgHe.SM.portHelpercadf3ae518f6 hn h
    rw [h2] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCT0
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) L
  have hXc : Continuous fun h : UJ ε' => ap T (π (emb e (um h)) η) := hFc.comp (continuous_embU hF)
  have hrp : ∀ h : UJ ε', hs (um h) ^ (-(a + L)) * hs (um h) ^ L = hs (um h) ^ (-a) := fun h => by
    have hpos : 0 < hs (um h) := lt_of_lt_of_le one_pos (PositivityTheory.RgHe.SM.portHelpercadf3ae518f6 hn h)
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
    congr 1; ring
  have bound : ∀ b : H, ∀ h : UJ ε', ‖c h * ⟪b, ap T (π (emb e (um h)) η)⟫_ℂ‖ ≤ K₀ * ‖b‖ * hs (um h) ^ (-a) := by
    intro b h
    rw [norm_mul]
    calc _ ≤ (C' * hs (um h) ^ (-(a + L))) * (‖b‖ * (CT * 2 ^ L * hs (um h) ^ L)) :=
          mul_le_mul (hcb' h) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hX h) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg hC'0 (Real.rpow_nonneg (PositivityTheory.RgHe.SM.portHelper78354f5a52ff _) _))
      _ = K₀ * ‖b‖ * (hs (um h) ^ (-(a + L)) * hs (um h) ^ L) := by rw [hK₀]; ring
      _ = _ := by rw [hrp]
  have integ : ∀ b : H, Integrable (fun h : UJ ε' => c h * ⟪b, ap T (π (emb e (um h)) η)⟫_ℂ) ν := fun b =>
    (hIntR n ε' ν hν hn _ (K₀ * ‖b‖) a (hc.mul (continuous_const.inner hXc)) le_rfl (bound b)).1

  have hw : Integrable (fun h : UJ ε' => hs (um h) ^ (-a)) ν := by
    have hcw : Continuous fun h : UJ ε' => ((hs (um h) ^ (-a) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_hs_um.rpow_const fun h =>
        Or.inl (lt_of_lt_of_le one_pos (PositivityTheory.RgHe.SM.portHelpercadf3ae518f6 hn h)).ne')
    have := (hIntR n ε' ν hν hn _ 1 a hcw le_rfl fun h => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (PositivityTheory.RgHe.SM.portHelper78354f5a52ff _) _), one_mul]).1
    simpa using this.re
  refine ⟨integ b, ?_⟩

  set Λ : H → ℂ := fun b => ∫ h : UJ ε', c h * ⟪b, ap T (π (emb e (um h)) η)⟫_ℂ ∂ν with hΛ
  obtain ⟨T', hT'⟩ := span_adj hS L T hT
  have hS0 : ∀ b ∈ S, Λ b = 0 := by
    intro b hb
    have e1 : ∀ h : UJ ε', c h * ⟪b, ap T (π (emb e (um h)) η)⟫_ℂ =
        c h * ⟪(T' ⟨b, hb⟩ : H), π (emb e (um h)) η⟫_ℂ := fun h => by
      have hm : π (emb e (um h)) η ∈ S := hS.stab _ (embU hF h).2 _ η.2
      rw [ap_of_mem _ hm, hT' ⟨_, hm⟩ ⟨b, hb⟩]
    simp only [hΛ, e1]
    exact hzero _ _

  have hlip : ∀ b b' : H, ‖Λ b - Λ b'‖ ≤ (K₀ * ∫ h, hs (um h) ^ (-a) ∂ν) * ‖b - b'‖ := by
    intro b b'
    have e1 : Λ b - Λ b' = ∫ h : UJ ε', c h * ⟪b - b', ap T (π (emb e (um h)) η)⟫_ℂ ∂ν := by
      simp only [hΛ]
      rw [← integral_sub (integ b) (integ b')]
      refine integral_congr_ae (.of_forall fun h => ?_)
      simp only [inner_sub_left, mul_sub]
    rw [e1]
    refine (norm_integral_le_of_norm_le (hw.const_mul (K₀ * ‖b - b'‖)) (.of_forall fun h => bound _ h)).trans
      (le_of_eq ?_)
    rw [integral_const_mul]; ring
  have hcont : Continuous Λ := by
    refine LipschitzWith.continuous (K := Real.toNNReal (K₀ * ∫ h, hs (um h) ^ (-a) ∂ν))
      (LipschitzWith.of_dist_le_mul fun b b' => ?_)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hK₀0 (integral_nonneg fun h =>
      Real.rpow_nonneg (PositivityTheory.RgHe.SM.portHelper78354f5a52ff _) _))]
    exact hlip b b'
  have hcl : IsClosed {b : H | Λ b = 0} := isClosed_eq hcont continuous_const
  have hall : closure (S : Set H) ⊆ {b : H | Λ b = 0} := closure_minimal (fun b hb => hS0 b hb) hcl
  rw [hD.closure_eq] at hall
  exact hall (Set.mem_univ b)
