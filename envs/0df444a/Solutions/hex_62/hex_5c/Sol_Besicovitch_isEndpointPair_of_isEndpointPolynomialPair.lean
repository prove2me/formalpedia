-- Prove2me | solution 1 for Besicovitch.isEndpointPair_of_isEndpointPolynomialPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:34.257087+00:00
-- url     : https://prove2.me/submissions/0ffb1b77-4e37-4e07-965f-870c80fa33cc

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution {c B : ℝ}
    (h : IsEndpointPolynomialPair c B) : IsEndpointPair c B := by
  let D := 4 * c ^ 2 - 2 * c - B
  let b := (2 * B - 3 * c ^ 2 + 2 * c - 1) / (c + 1)
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - c ^ 2
  let A := Real.sqrt A2
  let C := Real.sqrt C2
  let R := 3 * c * b + c ^ 2 - 1
  let x := (5 - B ^ 2) / 4
  let z := (1 + 4 * b ^ 2 - D ^ 2) / 4
  let k := (1 + b ^ 2 - c ^ 2) / 2
  simp only [IsEndpointPolynomialPair] at h
  rcases h with ⟨hc_lo, hc_hi, hB_lo, hB_hi, hA2, hC2, hR, hQ,
    hbalance, hgram, hx, hz, hk⟩
  change 0 < A2 at hA2
  change 0 < C2 at hC2
  change 0 < R at hR
  change 0 < R ^ 2 - A2 - C2 at hQ
  change x < 0 at hx
  change z < 0 at hz
  change k - x * z < 0 at hk
  have hA_sq : A ^ 2 = A2 := by
    simpa [A] using Real.sq_sqrt hA2.le
  have hC_sq : C ^ 2 = C2 := by
    simpa [C] using Real.sq_sqrt hC2.le
  have hA : 0 < A := by
    simpa [A] using Real.sqrt_pos.2 hA2
  have hC : 0 < C := by
    simpa [C] using Real.sqrt_pos.2 hC2
  have hbalance' : (R ^ 2 - A2 - C2) ^ 2 - 4 * A2 * C2 = 0 := by
    change endpointBalanceResidual c B = 0
    exact hbalance
  have hQ_eq : R ^ 2 - A2 - C2 = 2 * A * C := by
    rw [← hA_sq, ← hC_sq] at hbalance' hQ
    nlinarith [mul_pos hA hC]
  have hR_eq : A + C = R := by
    nlinarith [hQ_eq, hA_sq, hC_sq]
  have hgram' :
      (k - x * z) ^ 2 = (1 - x ^ 2) * (b ^ 2 - z ^ 2) := by
    apply sub_eq_zero.mp
    change endpointGramResidual c B = 0
    exact hgram
  dsimp only [IsEndpointPair]
  exact ⟨hc_lo, hc_hi, hB_lo, hB_hi, hR_eq, hgram', hx, hz, hk⟩
end Besicovitch
