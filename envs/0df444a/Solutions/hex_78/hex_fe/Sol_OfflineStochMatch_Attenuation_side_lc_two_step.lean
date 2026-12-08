-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_step
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:49:09.49583+00:00
-- url     : https://prove2.me/submissions/82c74dde-5093-4413-af0c-9fc7c7a57df9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_36.hex_b6.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_ibp

namespace OfflineStochMatch.Attenuation.IbpProof

open intervalIntegral

/-- Derivative of the survival product `Φ(v) = e^{-v Kc} ∏ (1 - v a_g)`. -/
lemma hasDeriv_Phi {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ) (Kc x : ℝ) :
    HasDerivAt (fun v => Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g))
      (-Kc * Real.exp (-(x * Kc)) * ∏ g ∈ E, (1 - x * a g)
        - Real.exp (-(x * Kc)) * ∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h)) x := by
  have hP := HasDerivAt.fun_finsetProd (u := E) (f := fun g v => 1 - v * a g) (f' := fun g => -a g)
      (x := x) (fun g _ => by simpa using ((hasDerivAt_id' x).mul_const (a g)).const_sub 1)
  have hE : HasDerivAt (fun v => Real.exp (-(v * Kc))) (Real.exp (-(x * Kc)) * (-Kc)) x := by
    have := ((hasDerivAt_id' x).mul_const Kc).neg.exp
    simpa using this
  refine (hE.mul hP).congr_deriv ?_
  simp only [smul_eq_mul]
  rw [show (∑ i ∈ E, (∏ j ∈ E.erase i, (1 - x * a j)) * -a i)
      = -∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h) by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro g _; ring]
  ring

lemma hasDeriv_beta (a κ x : ℝ) :
    HasDerivAt (fun v => 1 - v * a - Real.exp (-(v * κ)))
      (κ * Real.exp (-(x * κ)) - a) x := by
  have h1 := ((hasDerivAt_id' x).mul_const a).const_sub 1
  have h2 : HasDerivAt (fun v => Real.exp (-(v * κ))) (Real.exp (-(x * κ)) * (-κ)) x := by
    simpa using ((hasDerivAt_id' x).mul_const κ).neg.exp
  refine (h1.sub h2).congr_deriv ?_
  simp; ring


/-- The integration-by-parts identity behind the step lemma. -/
lemma ibp_identity {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (af pf κ Kc Rc : ℝ) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((∏ g ∈ E, (1 - v * a g)) *
              ((1 - pf) * (af - κ * Real.exp (-(v * κ)))
                + Rc * (1 - v * af - Real.exp (-(v * κ))))
            + (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
              (1 - v * af - Real.exp (-(v * κ)))))
      = -(Real.exp (-Kc) * (∏ g ∈ E, (1 - a g))) * (1 - af - Real.exp (-κ))
        + pf * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) *
            (κ * Real.exp (-(v * κ)) - af))
        - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
            ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
              + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
            (1 - v * af - Real.exp (-(v * κ)))) := by
  set Φ : ℝ → ℝ := fun v => Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) with hΦ
  set Φ' : ℝ → ℝ := fun x => -Kc * Real.exp (-(x * Kc)) * ∏ g ∈ E, (1 - x * a g)
        - Real.exp (-(x * Kc)) * ∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h) with hΦ'
  set β : ℝ → ℝ := fun v => 1 - v * af - Real.exp (-(v * κ)) with hβ
  set w : ℝ → ℝ := fun x => κ * Real.exp (-(x * κ)) - af with hw
  set Pt : ℝ → ℝ := fun v => Real.exp (-(v * Kc)) *
            ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
              + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
            (1 - v * af - Real.exp (-(v * κ))) with hPt
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v => Φ v * β v) (Φ' x * β x + Φ x * w x) x := by
    intro x _
    exact (hasDeriv_Phi E a Kc x).mul (hasDeriv_beta af κ x)
  have hcont1 : Continuous (fun x => Φ' x * β x + Φ x * w x) := by
    simp only [hΦ, hΦ', hβ, hw]; fun_prop
  have hFTC := integral_eq_sub_of_hasDerivAt hd (hcont1.intervalIntegrable 0 1)
  have hc2 : Continuous (fun v => Φ v * w v) := by simp only [hΦ, hw]; fun_prop
  have hc3 : Continuous Pt := by simp only [hPt]; fun_prop
  have hpt : ∀ v, Real.exp (-(v * Kc)) *
          ((∏ g ∈ E, (1 - v * a g)) *
              ((1 - pf) * (af - κ * Real.exp (-(v * κ)))
                + Rc * (1 - v * af - Real.exp (-(v * κ))))
            + (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
              (1 - v * af - Real.exp (-(v * κ))))
        = pf * (Φ v * w v) - (Φ' v * β v + Φ v * w v) - Pt v := by
    intro v
    have hS : (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
        = (∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - v * a h))
          - ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro g _; ring
    simp only [hΦ, hΦ', hβ, hw, hPt]
    rw [hS]; ring
  rw [intervalIntegral.integral_congr (fun v _ => hpt v)]
  have hA : Continuous (fun x => pf * (Φ x * w x)) := continuous_const.mul hc2
  have hB : Continuous (fun x => pf * (Φ x * w x) - (Φ' x * β x + Φ x * w x)) := hA.sub hcont1
  rw [intervalIntegral.integral_sub (f := fun x => pf * (Φ x * w x) - (Φ' x * β x + Φ x * w x))
      (g := Pt) (hB.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_sub (f := fun x => pf * (Φ x * w x))
      (g := fun x => Φ' x * β x + Φ x * w x) (hA.intervalIntegrable 0 1)
      (hcont1.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_const_mul, hFTC]
  simp only [hΦ, hβ, hw, hPt]
  simp
  ring

end OfflineStochMatch.Attenuation.IbpProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.IbpProof in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R c K Θ : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hΘ : Θ = c * R)
    (hbud : ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2)))))))
      + ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p f) * (a f / (1 - p f * a f / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by
  have h := side_lc_two_step_ibp D a p f hf hp ha hmax Kc Rc R c K Θ hRc hRcK hR hc hK hΘ hbud hRlow
  rw [ibp_identity (D.erase f) a p (a f) (p f) (a f / (1 - p f * a f / 2)) Kc Rc]
  linarith
