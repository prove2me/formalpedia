-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positiveAlphaCandidateLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:48:25.937438+00:00
-- url     : https://prove2.me/submissions/10465301-6600-4242-bb51-a40bf6c867f6

import Theorems.hex_2d.hex_45.Thm_Kyprianou_Ch05_WorkerF_conditionalOvershootMeasureFamily
import Theorems.hex_f1.hex_cc.Thm_Kyprianou_Ch05_WorkerF_exponentialMeasurePackage
import Theorems.hex_9e.hex_3d.Thm_Kyprianou_Ch05_WorkerF_tiltedJumpMeasurePackage
import Theorems.hex_c4.hex_ad.Thm_Kyprianou_Ch05_WorkerF_tiltedJumpTailVanishes
import Theorems.hex_b1.hex_3c.Thm_Kyprianou_Ch05_WorkerF_candidateLawFromKernelMeasures
import Theorems.hex_71.hex_5f.Thm_Kyprianou_Ch05_exercise58_crossingProbability
import Theorems.hex_ef.hex_e1.Thm_Kyprianou_Ch05_exercise58_tailRatioLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d alpha : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hClassL : IsTailRatioClassL (U 0) alpha)
    (hExtMoment : IntegrableOn
      (fun z : Real => Real.exp (alpha*z)-1) (Set.Ioi 0) Pi)
    (hExtendedPhi : Phi (-alpha) = eta-d*alpha +
      ∫ z in Set.Ioi (0 : Real),
         (1-Real.exp (alpha*z)) ∂Pi)
 :
  (0 < alpha →
     ∃ G : Measure Real, IsProbabilityMeasure G ∧
       G (Set.Iio (0 : Real)) = 0 ∧
       G {0} = ENNReal.ofReal (d*alpha/eta) ∧
       (∀ u : Real, 0 ≤ u →
         (G (Set.Ioi u)).toReal =
           limitingKilledOvershootTail eta alpha Phi Pi u) ∧
       (∀ beta : Real, 0 ≤ beta →
         ∫ z in Set.Ioi (0 : Real),
           Real.exp (-beta*z) ∂G =
           (alpha*Phi beta / (eta*(alpha+beta))) -
              d*alpha/eta) ∧
       (∀ u : Real, 0 < u →
         Tendsto
           (fun x : Real =>
             (P {omega : Omega |
               PassageFinite Y death x omega ∧
               u < passageOvershoot Y death x omega}).toReal /
                 (P {omega : Omega |
                   PassageFinite Y death x omega}).toReal)
           atTop (nhds ((G (Set.Ioi u)).toReal))))
 := by
  intro ha
  let J : ℝ := ∫ z in Ioi (0 : ℝ), Real.exp (alpha*z)-1 ∂Pi
  let T : ℝ → ℝ := fun u => ∫ z in Ioi u, Real.exp (alpha*z)-Real.exp (alpha*u) ∂Pi
  let A : ℝ → ℝ := fun b => ∫ z in Ioi (0 : ℝ), 1-Real.exp (-b*z) ∂Pi
  let k : ℝ → ℝ := fun b => alpha/(alpha+b)*(J+A b)
  let L : ℝ → ℝ := fun b => alpha*Phi b/(eta*(alpha+b))
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < (P {w | PassageFinite Y death x w}).toReal := by
    rw [exercise58_crossingProbability P Y death eta d alpha Pi Phi U hEta hKilled
      hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi x hx]
    exact mul_pos hEta (hClassL.2.2.2.2.1 x hx)
  obtain ⟨N,hNm,hNs,hNt,hNl⟩ := WorkerF.conditionalOvershootMeasureFamily P Y death eta hKilled hp
  obtain ⟨E,hE,hEs,hEa,hEt,hEl⟩ := WorkerF.exponentialMeasurePackage alpha ha
  obtain ⟨K,hK,hKs,hKa,hKm,hKt,hKl⟩ := WorkerF.tiltedJumpMeasurePackage Pi alpha ha
    hTriplet.2.2.2.1 hExtMoment
  letI := hE
  letI := hK
  have hJ : 0 ≤ J := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ha.le hz.le))
  have hT (u : ℝ) (hu : 0 ≤ u) : 0 ≤ T u := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := u))] with z hz
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le ha.le))
  have hA (b : ℝ) (hb : 0 ≤ b) : 0 ≤ A b := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz.le))
  have hc : Phi (-alpha) = eta-d*alpha-J := by
    rw [hExtendedPhi]
    have he : (fun z : ℝ => 1-Real.exp (alpha*z)) = fun z => -(Real.exp (alpha*z)-1) := by
      funext z
      ring
    rw [he,integral_neg]
    exact sub_eq_add_neg _ _ |>.symm
  have hphi (b : ℝ) (hb : 0 ≤ b) : Phi b = eta+d*b+A b := hTriplet.2.2.2.2 b hb
  have hm : 0 ≤ d*alpha/eta := div_nonneg (mul_nonneg hTriplet.2.1 ha.le) hEta.le
  have hMass : d*alpha/eta+Phi (-alpha)/eta+1/eta*J = 1 := by
    rw [hc]
    field_simp [ne_of_gt hEta] <;> ring
  have hL (b : ℝ) (hb : 0 ≤ b) :
      L b = d*alpha/eta+Phi (-alpha)/eta*(alpha/(alpha+b))+1/eta*k b := by
    dsimp [L,k]
    rw [hc,hphi b hb]
    field_simp [ne_of_gt hEta, ne_of_gt (add_pos_of_pos_of_nonneg ha hb)] <;> ring
  have hLn (b : ℝ) (hb : 0 ≤ b) : 0 ≤ L b := by
    dsimp [L]
    rw [hphi b hb]
    exact div_nonneg (mul_nonneg ha.le (by linarith [mul_nonneg hTriplet.2.1 hb,hA b hb]))
      (mul_nonneg hEta.le (add_nonneg ha.le hb))
  have hk (b : ℝ) (hb : 0 ≤ b) : 0 ≤ k b :=
    mul_nonneg (div_nonneg ha.le (add_nonneg ha.le hb)) (add_nonneg hJ (hA b hb))
  have hkl (b : ℝ) (hb : 0 ≤ b) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂K) = ENNReal.ofReal (k b) := by
    rw [hKl b hb]
    change _ = ENNReal.ofReal (alpha/(alpha+b)*(J+A b))
    rw [ENNReal.ofReal_mul (div_nonneg ha.le (add_nonneg ha.le hb)), ENNReal.ofReal_add hJ (hA b hb)]
  have hF (b : ℝ) (hb : 0 ≤ b) : Tendsto (fun x => conditionalOvershootTransform P Y death b x)
      atTop (nhds (L b)) := by
    have ht := exercise58_tailRatioLimit P Y death eta d alpha Pi Phi U hEta hKilled
      hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi b hb
    by_cases h : b = 0
    · subst b
      have h0 : L 0 = 1 := by
        dsimp [L]
        rw [hphi 0 le_rfl]
        simp [A]
        field_simp [ne_of_gt ha,ne_of_gt hEta]
      simpa [h0] using ht
    · have he : (Phi b / eta)*(alpha/(alpha+b)) = L b := by
        dsimp [L]
        field_simp [ne_of_gt hEta, ne_of_gt (add_pos_of_pos_of_nonneg ha hb)] <;> ring
      simpa [h,he] using ht
  obtain ⟨G,hG,hGs,hGa,hGt,hGl,hGc⟩ := WorkerF.candidateLawFromKernelMeasures
    N E K alpha (d*alpha/eta) (Phi (-alpha)/eta) (1/eta) J ha hm
    (div_nonneg zero_le_one hEta.le) hJ T k L
    (fun b x => conditionalOvershootTransform P Y death b x) hT hk
    (WorkerF.tiltedJumpTailVanishes Pi alpha ha.le hExtMoment) hMass hNs hNm hEs hKs hEa hKa
    hKm hEt hKt hEl hkl
    (fun b hb => (eventually_ge_atTop (0 : ℝ)).mono fun x hx => hNl b x hb hx)
    hF hL hLn
  refine ⟨G,hG,hGs,hGa,?_,hGl,?_⟩
  · intro u hu
    rw [hGt u hu]
    unfold limitingKilledOvershootTail
    dsimp [T]
    ring
  · intro u hu
    apply (hGc u hu).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hNt x u hx
