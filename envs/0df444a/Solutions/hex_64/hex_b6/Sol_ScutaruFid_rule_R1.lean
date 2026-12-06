-- Prove2me | solution 1 for ScutaruFid.rule_R1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:53:41.546386+00:00
-- url     : https://prove2.me/submissions/ee6b8ecc-91e3-4423-9b01-76b6112a506d

import Mathlib
import Definitions.hex_75.hex_fa.Def_ScutaruFid_gaussKernel
namespace ScutaruFid

/-- **Rule R1: composition of Gaussian kernels**, eq. (5) (corrected: `(k₁ + l₂)²` in `G`).
Scutaru, arXiv:quant-ph/9708013v1, eq. (5), p.1: "Let us denote by A, B, D, L, K and G the
corresponding parameters of the Gaussian <x|ρ1ρ2|y>. Then the semigroup composition law (the rule
R1) is given by A = a1 − b1²/(d1 + a2), D = d2 − b2²/(d1 + a2), B = −b1b2/(d1 + a2),
L = l1 − (k1 + l2)b1/(d1 + a2), K = k2 − (k1 + l2)b2/(d1 + a2),
G = g1 + g2 + (k1 + l2)/(4(d1 + a2)) + ln √(π/(d1 + a2))".

For complex parameters with `Re(d₁ + a₂) > 0` and all real `x, y`,
`∫ K₁(x, z) K₂(z, y) dz = exp[−(Ax² + Dy² + 2Bxy) + Lx + Ky + G]` with `A, B, D, L, K` as printed
and `G = g₁ + g₂ + (k₁ + l₂)²/(4(d₁ + a₂)) + ½ log(π/(d₁ + a₂))`.

**Formalization Note** The page prints `(k₁ + l₂)` unsquared in `G`; completing the square gives
`(k₁ + l₂)²`. `ln √(π/c)` is written `½ log(π/c)` with the principal complex logarithm (for
`Re c > 0` this is the logarithm of the principal square root). -/

theorem _root_.solution (a₁ b₁ d₁ l₁ k₁ g₁ a₂ b₂ d₂ l₂ k₂ g₂ : ℂ) (hc : 0 < (d₁ + a₂).re) (x y : ℝ) :
    let c := d₁ + a₂
    (∫ z : ℝ, gaussKernel a₁ b₁ d₁ l₁ k₁ g₁ x z * gaussKernel a₂ b₂ d₂ l₂ k₂ g₂ z y) =
      gaussKernel (a₁ - b₁ ^ 2 / c) (-(b₁ * b₂) / c) (d₂ - b₂ ^ 2 / c)
        (l₁ - (k₁ + l₂) * b₁ / c) (k₂ - (k₁ + l₂) * b₂ / c)
        (g₁ + g₂ + (k₁ + l₂) ^ 2 / (4 * c) + (1 / 2) * Complex.log ((Real.pi : ℂ) / c)) x y := by
  let c := d₁ + a₂
  let t := k₁ + l₂ - 2*b₁*(x:ℂ) - 2*b₂*(y:ℂ)
  let v := -a₁*(x:ℂ)^2 - d₂*(y:ℂ)^2 + l₁*(x:ℂ) + k₂*(y:ℂ) + g₁ + g₂
  have h0 : c ≠ 0 := by intro e; change 0 < c.re at hc; simp [e] at hc
  have hn : (-c).re < 0 := by rw [Complex.neg_re]; exact neg_lt_zero.mpr hc
  have combine (z : ℝ) : gaussKernel a₁ b₁ d₁ l₁ k₁ g₁ x z * gaussKernel a₂ b₂ d₂ l₂ k₂ g₂ z y = Complex.exp (-c*(z:ℂ)^2+t*z+v) := by
    unfold gaussKernel; rw [←Complex.exp_add]; congr 1; dsimp [c,t,v]; ring
  dsimp only; simp_rw [combine]; rw [integral_cexp_quadratic hn,neg_neg]
  have hp : (Real.pi:ℂ)/c ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h0
  rw [Complex.cpow_def_of_ne_zero hp,←Complex.exp_add]; unfold gaussKernel; congr 1
  change _ = -((a₁-b₁^2/c)*(x:ℂ)^2+(d₂-b₂^2/c)*(y:ℂ)^2+2*(-(b₁*b₂)/c)*(x:ℂ)*(y:ℂ))+(l₁-(k₁+l₂)*b₁/c)*(x:ℂ)+(k₂-(k₁+l₂)*b₂/c)*(y:ℂ)+(g₁+g₂+(k₁+l₂)^2/(4*c)+1/2*Complex.log ((Real.pi:ℂ)/c))
  dsimp only [t,v]; field_simp [h0]; ring

end ScutaruFid
