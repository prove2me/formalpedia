-- Prove2me | solution 1 for Besicovitch.endpointBalanceCleared_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:20.920248+00:00
-- url     : https://prove2.me/submissions/6dff5207-1ffb-426d-962e-01bddc78b87a

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
section
@[expose] public section
noncomputable section
open Function NNReal Set
namespace Besicovitch
namespace DenseEndpoint
open DenseBivariatePolynomial
end DenseEndpoint
private theorem balance_clear_denominator (q K A C : ℝ) (hq : q ≠ 0) :
    q ^ 4 * (((K / q) ^ 2 - A - C) ^ 2 - 4 * A * C) =
      (K ^ 2 - (A + C) * q ^ 2) ^ 2 - 4 * A * C * q ^ 4 := by
  field_simp [hq]
  ring
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution (s B : ℝ) (hq : 2 * s + 1 ≠ 0) :
    endpointBalanceCleared s B =
      (2 * s + 1) ^ 4 * endpointBalanceResidual (2 * s) B := by
  let q := 2 * s + 1
  let p := 2 * B - 12 * s ^ 2 + 4 * s - 1
  let D := 16 * s ^ 2 - 4 * s - B
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - 4 * s ^ 2
  let K := 6 * s * p + (4 * s ^ 2 - 1) * q
  have hR : 6 * s * (p / q) + 4 * s ^ 2 - 1 = K / q := by
    field_simp [q, hq]
    simp only [K, p]
    ring
  have hb₀ : 2 * B - 3 * (2 * s) ^ 2 + 2 * (2 * s) - 1 = p := by
    simp only [p]
    ring
  have hD₀ : 4 * (2 * s) ^ 2 - 2 * (2 * s) - B = D := by
    simp only [D]
    ring
  have hc₀ : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
  rw [endpointBalanceResidual, hb₀, hD₀, hc₀]
  rw [show 3 * (2 * s) * (p / (2 * s + 1)) + 4 * s ^ 2 - 1 =
    6 * s * (p / q) + 4 * s ^ 2 - 1 by simp only [q]; ring]
  change endpointBalanceCleared s B = q ^ 4 *
    (((6 * s * (p / q) + 4 * s ^ 2 - 1) ^ 2 - A2 - C2) ^ 2 - 4 * A2 * C2)
  rw [hR, endpointBalanceCleared]
  exact (balance_clear_denominator q K A2 C2 hq).symm
end Besicovitch
