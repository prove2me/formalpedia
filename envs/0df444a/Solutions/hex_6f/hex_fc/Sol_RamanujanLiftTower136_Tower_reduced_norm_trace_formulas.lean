-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.reduced_norm_trace_formulas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:17:03.287556+00:00
-- url     : https://prove2.me/submissions/da87f9b0-e5a2-4834-88a3-0922957b0f27

import Mathlib

namespace RLT136RN
open Quaternion

theorem nrd_formula {R : Type} [CommRing R] (x : ℍ[R, -1, -3]) :
    (x * star x).re = x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2 ∧
    (x * star x).imI = 0 ∧ (x * star x).imJ = 0 ∧ (x * star x).imK = 0 ∧
    (x + star x).re = 2 * x.re ∧ (x + star x).imI = 0 ∧ (x + star x).imJ = 0 ∧
    (x + star x).imK = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

theorem nrd_mul {R : Type} [CommRing R] (x y : ℍ[R, -1, -3]) :
    (x * y).re ^ 2 + (x * y).imI ^ 2 + 3 * (x * y).imJ ^ 2 + 3 * (x * y).imK ^ 2 =
      (x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2) *
        (y.re ^ 2 + y.imI ^ 2 + 3 * y.imJ ^ 2 + 3 * y.imK ^ 2) := by
  simp; ring

theorem inv_formula {K : Type} [Field K] (x : ℍ[K, -1, -3])
    (h : x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2 ≠ 0) :
    x * ((x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2)⁻¹ • star x) = 1 := by
  ext <;> simp <;> field_simp <;> (try ring_nf) <;> simp

end RLT136RN

open Quaternion

theorem solution :
    (∀ {R : Type} [CommRing R] (x : ℍ[R, -1, -3]),
      (x * star x).re = x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2 ∧
      (x * star x).imI = 0 ∧ (x * star x).imJ = 0 ∧ (x * star x).imK = 0 ∧
      (x + star x).re = 2 * x.re ∧ (x + star x).imI = 0 ∧ (x + star x).imJ = 0 ∧
      (x + star x).imK = 0) ∧
    (∀ {R : Type} [CommRing R] (x y : ℍ[R, -1, -3]),
      (x * y).re ^ 2 + (x * y).imI ^ 2 + 3 * (x * y).imJ ^ 2 + 3 * (x * y).imK ^ 2 =
        (x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2) *
          (y.re ^ 2 + y.imI ^ 2 + 3 * y.imJ ^ 2 + 3 * y.imK ^ 2)) ∧
    (∀ {K : Type} [Field K] (x : ℍ[K, -1, -3]),
      x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2 ≠ 0 →
      x * ((x.re ^ 2 + x.imI ^ 2 + 3 * x.imJ ^ 2 + 3 * x.imK ^ 2)⁻¹ • star x) = 1) :=
  ⟨fun x => RLT136RN.nrd_formula x, fun x y => RLT136RN.nrd_mul x y,
    fun x h => RLT136RN.inv_formula x h⟩
