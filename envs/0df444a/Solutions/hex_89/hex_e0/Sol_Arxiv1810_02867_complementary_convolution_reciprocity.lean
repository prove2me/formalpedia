-- Prove2me | solution 1 for Arxiv1810_02867.complementary_convolution_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-11-28T02:02:55.239501+00:00
-- url     : https://prove2.me/submissions/08220f2d-8f9f-44e5-b42b-c59da9ac3619

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Arxiv1810_02867_Basic

open MeasureTheory Matrix

noncomputable section
namespace Arxiv1810_02867.ComplementaryReciprocityProof

/-- Coordinate-line product differentiation for the actual definition of `pd`. -/
theorem pd_mul_sub (f g h k : Plane → ℂ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ 1 h) (hk : ContDiff ℝ 1 k) (r : Fin 2) (x : Plane) :
    pd r (fun y => f y * g y - h y * k y) x =
      pd r f x * g x + f x * pd r g x -
        (pd r h x * k x + h x * pd r k x) := by
  have hd (a : Plane → ℂ) (ha : ContDiff ℝ 1 a) :
      HasDerivAt (fun y => a (Function.update x r y)) (pd r a x) (x r) :=
    ((ha.comp (contDiff_update 1 x r)).differentiable (by norm_num) (x r)).hasDerivAt
  have hp := (((hd f hf).fun_mul (hd g hg)).fun_sub
    ((hd h hh).fun_mul (hd k hk))).deriv
  simpa only [pd, Function.update_eq_self] using hp

/-- Cancellation of the medium terms in the local bilinear-flux divergence. -/
theorem divergence_identity (ω : ℝ) (D : Set Plane) (SA SB : FreqState)
    (hA : FreqEqs ω SA D) (hB : FreqEqs ω SB D)
    (hregA : SA.Regular) (hregB : SB.Regular)
    (hsym : ∀ x r s, SB.beta x r s = SB.beta x s r)
    (halpha : SA.alpha = SB.alpha) (hbeta : SA.beta = SB.beta)
    (hgamma : SA.gamma = fun x r => -SB.gamma x r) (x : Plane) (hx : x ∈ D) :
    (∑ r, pd r (fun y => SA.P y * SB.Q y r - SA.Q y r * SB.P y) x) =
      ∑ r, (SA.C x r * SB.Q x r - SA.Q x r * SB.C x r) +
        SA.P x * SB.B x - SA.B x * SB.P x := by
  have hQA (r : Fin 2) : ContDiff ℝ 1 (fun y => SA.Q y r) :=
    (contDiff_apply ℝ ℂ r).comp hregA.2.1
  have hQB (r : Fin 2) : ContDiff ℝ 1 (fun y => SB.Q y r) :=
    (contDiff_apply ℝ ℂ r).comp hregB.2.1
  simp_rw [pd_mul_sub _ _ _ _ hregA.1 (hQB _) (hQA _) hregB.1]
  have ha0 := (hA x hx).1
  have hb0 := (hB x hx).1
  have ha1 := (hA x hx).2 0
  have ha2 := (hA x hx).2 1
  have hb1 := (hB x hx).2 0
  have hb2 := (hB x hx).2 1
  simp only [halpha, hbeta, hgamma, Complex.ofReal_neg, Fin.sum_univ_two] at ha0 ha1 ha2
  simp only [Fin.sum_univ_two] at hb0 hb1 hb2 ⊢
  rw [hsym x 0 1] at ha1 hb1
  linear_combination SB.Q x 0 * ha1 + SB.Q x 1 * ha2 -
    SA.Q x 0 * hb1 - SA.Q x 1 * hb2 + SA.P x * hb0 - SB.P x * ha0

end ComplementaryReciprocityProof
end Arxiv1810_02867

open Arxiv1810_02867

/-- Complementary-medium convolution reciprocity, with the original Gauss-domain hypothesis. -/
theorem solution (ω : ℝ) (G : GaussDomain) (SA SB : FreqState)
    (hA : FreqEqs ω SA G.D) (hB : FreqEqs ω SB G.D) (hregA : SA.Regular) (hregB : SB.Regular)
    (hsym : ∀ x r s, SB.beta x r s = SB.beta x s r)
    (halpha : SA.alpha = SB.alpha) (hbeta : SA.beta = SB.beta)
    (hgamma : SA.gamma = fun x r => -SB.gamma x r) :
    ∫ x, ∑ r, (SA.P x * SB.Q x r - SA.Q x r * SB.P x) * (G.normal x r : ℂ) ∂G.sigma =
      ∫ x in G.D, (∑ r, (SA.C x r * SB.Q x r - SA.Q x r * SB.C x r) +
          SA.P x * SB.B x - SA.B x * SB.P x) := by
  let F : Plane → Fin 2 → ℂ := fun x r => SA.P x * SB.Q x r - SA.Q x r * SB.P x
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    intro r
    exact (hregA.1.mul ((contDiff_apply ℝ ℂ r).comp hregB.2.1)).sub
      (((contDiff_apply ℝ ℂ r).comp hregA.2.1).mul hregB.1)
  calc
    _ = ∫ x in G.D, ∑ r, pd r (fun y => F y r) x := G.gauss F hF
    _ = _ := setIntegral_congr_fun G.isOpen_D.measurableSet (fun x hx =>
      ComplementaryReciprocityProof.divergence_identity ω G.D SA SB hA hB hregA hregB
        hsym halpha hbeta hgamma x hx)

