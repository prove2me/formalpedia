-- Prove2me | solution 1 for GlobalTheory.SqIsoIsom.sqIso_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:53:44.253808+00:00
-- url     : https://prove2.me/submissions/78f320cc-db83-4727-8c56-7a63f591e664

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_SqIsoIsom_mulL_apply
import Theorems.hex_10.hex_99.Thm_GlobalTheory_SqIsoIsom_mulN_eq
import Theorems.hex_a9.hex_0b.Thm_GlobalTheory_SqIsoIsom_fderiv_mulN
import Theorems.hex_a6.hex_84.Thm_GlobalTheory_SqIsoIsom_mulN_transl
import Theorems.hex_b3.hex_11.Thm_GlobalTheory_SqIsoIsom_ddc_lin
import Theorems.hex_d4.hex_f0.Thm_GlobalTheory_SqIsoIsom_ddc_comp_mulN
import Theorems.hex_fd.hex_46.Thm_GlobalTheory_SqIsoIsom_contDiffOn_of_holo
import Theorems.hex_a5.hex_0e.Thm_GlobalTheory_SqIsoIsom_ddc_log_normSq
import Theorems.hex_77.hex_66.Thm_GlobalTheory_T_flat_form_mul_pull_zero_section
import Theorems.hex_fd.hex_65.Thm_GlobalTheory_T_metric_determined_by_curvature_zero_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SqIsoIsom
namespace GlobalTheory.SqIsoIsom
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), IsFactor B τ (stdLat g) j → (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → IsRigidification B r → InducesPolarisation B τ (stdLat g) j → ∀ n : ℤ, ∀ h φ, IsCubicalMetric B τ j r h → IsSquareIso B τ j r n φ → IsIsometry B (fun P => h (mulN n P)) (fun P => h P ^ (n.natAbs ^ 2)) φ := by
  intro g E _ _ _ B τ hτ j r hj hsym hr hpol n h φ hh hφ
  have hB : IsOpen B := hτ.1
  have hcov : IsOpen (cov B g) := hB.prod isOpen_univ
  have hmap : Set.MapsTo (mulN n) (cov B g) (cov B g) := fun P hP => ⟨hP.1, trivial⟩
  set N := n.natAbs ^ 2 with hN
  obtain ⟨⟨hsm, hpos, htr⟩, hch, hz⟩ := hh
  obtain ⟨⟨hφd, hφ0, hφtr⟩, hφz⟩ := hφ
  have hφs : ContDiffOn ℝ ∞ φ (cov B g) := contDiffOn_of_holo hcov hφd
  have hlogh : ContDiffOn ℝ ∞ (fun Q => Real.log (h Q)) (cov B g) :=
    hsm.log fun Q hQ => (hpos Q hQ).ne'
  have hnφ : ContDiffOn ℝ ∞ (fun Q => ‖φ Q‖ ^ 2) (cov B g) :=
    (contDiff_norm_sq ℝ).comp_contDiffOn hφs
  have hlogφ : ContDiffOn ℝ ∞ (fun Q => Real.log (‖φ Q‖ ^ 2)) (cov B g) :=
    hnφ.log fun Q hQ => pow_ne_zero _ (norm_ne_zero_iff.2 (hφ0 Q hQ))
  have M1 : IsMetric B τ (stdLat g) (mulPullFactor n j) (fun P => h (mulN n P)) := by
    refine ⟨?_, fun P hP => hpos _ (hmap hP), fun l hl P hP => ?_⟩
    · rw [mulN_eq]
      exact hsm.comp (mulL (E := E) (g := g) n).contDiff.contDiffOn (by rw [← mulN_eq]; exact hmap)
    · simp only [mulPullFactor]
      rw [mulN_transl]
      exact htr _ ((stdLat g).smul_mem n hl) _ (hmap hP)
  have M2 : IsMetric B τ (stdLat g) (mulPullFactor n j) (fun P => h P ^ N * ‖φ P‖ ^ 2) := by
    refine ⟨(hsm.pow N).mul hnφ, fun P hP => mul_pos (pow_pos (hpos P hP) N)
      (pow_pos (norm_pos_iff.2 (hφ0 P hP)) 2), fun l hl P hP => ?_⟩
    have e1 := congrArg (fun x : ℂ => ‖x‖) (hφtr l hl P hP)
    simp only [norm_mul, norm_pow] at e1
    have e2 := htr l hl P hP
    show h (transl τ l P) ^ N * ‖φ (transl τ l P)‖ ^ 2 * ‖mulPullFactor n j l P‖ ^ 2 = h P ^ N * ‖φ P‖ ^ 2
    rw [← e2]
    calc h (transl τ l P) ^ N * ‖φ (transl τ l P)‖ ^ 2 * ‖mulPullFactor n j l P‖ ^ 2
        = h (transl τ l P) ^ N * (‖φ (transl τ l P)‖ * ‖mulPullFactor n j l P‖) ^ 2 := by ring
      _ = h (transl τ l P) ^ N * (‖j l P‖ ^ N * ‖φ P‖) ^ 2 := by rw [e1]
      _ = (h (transl τ l P) * ‖j l P‖ ^ 2) ^ N * ‖φ P‖ ^ 2 := by ring
  have hlin : ∀ Q ∈ cov B g, Real.log (h Q ^ N * ‖φ Q‖ ^ 2) =
      (N : ℝ) * Real.log (h Q) + Real.log (‖φ Q‖ ^ 2) := by
    intro Q hQ
    rw [Real.log_mul (pow_ne_zero _ (hpos Q hQ).ne')
      (pow_ne_zero _ (norm_ne_zero_iff.2 (hφ0 Q hQ))), Real.log_pow]
  have D : ∀ P ∈ cov B g, ∀ v w : Pt E g, ddc (fun Q => Real.log (h (mulN n Q))) P v w =
      ddc (fun Q => Real.log (h Q ^ N * ‖φ Q‖ ^ 2)) P v w := by
    intro P hP v w
    have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [ddc_comp_mulN (u := fun Q => Real.log (h Q)) n hcov hmap (hlogh.of_le h2le) P hP v w,
      ddc_lin (N : ℝ) hcov (hlogh.of_le h2le) (hlogφ.of_le h2le) hlin P hP v w,
      ddc_log_normSq hcov hφd hφ0 P hP v w]
    have c1 := hch (mulN n P) (hmap hP) (mulN n v) (mulN n w)
    have c2 := hch P hP v w
    have hp := (GlobalTheory.T.flat_form_mul_pull_zero_section hτ).1 n P hP
    have hp2 : om0 τ (mulN n P) ![mulN n v, mulN n w] = (n : ℝ) ^ 2 * om0 τ P ![v, w] := by
      have := congrArg (fun α : Form2 E g => α ![v, w]) hp
      simp only [pull, fderiv_mulN, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul] at this
      have hv : (⇑(mulL (E := E) (g := g) n) ∘ ![v, w]) = ![mulN n v, mulN n w] := by
        funext i
        fin_cases i <;> simp [mulL_apply]
      rw [hv] at this
      exact this
    have hNr : ((N : ℕ) : ℝ) = (n : ℝ) ^ 2 := by rw [hN, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [hNr]
    linear_combination (-1 : ℝ) * c1 - hp2 + (n : ℝ) ^ 2 * c2
  have Z : ∀ b ∈ B, h (mulN n (zeroSec g b)) = h (zeroSec g b) ^ N * ‖φ (zeroSec g b)‖ ^ 2 := by
    intro b hb
    have e0 : mulN n (zeroSec g b) = (zeroSec g b : Pt E g) := by simp [mulN, zeroSec]
    rw [e0]
    have hzb := hz b hb
    have hφb := congrArg (fun x : ℂ => ‖x‖ ^ 2) (hφz b hb)
    simp only [norm_mul, norm_pow, mul_pow] at hφb
    have hr0 : ‖r b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hr.2 b hb))
    apply mul_right_cancel₀ hr0
    calc h (zeroSec g b) * ‖r b‖ ^ 2 = 1 := hzb
      _ = (h (zeroSec g b) * ‖r b‖ ^ 2) ^ N := by rw [hzb, one_pow]
      _ = h (zeroSec g b) ^ N * (‖φ (zeroSec g b)‖ ^ 2 * ‖r b‖ ^ 2) := by
          rw [hφb, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 N]
      _ = _ := by ring
  intro P hP
  exact (GlobalTheory.T.metric_determined_by_curvature_zero_section hτ (mulPullFactor n j) _ _ M1 M2 D Z hP).symm
end GlobalTheory.SqIsoIsom
