-- Prove2me | solution 2 for AvramDividend.Classical.avram_gledger79_original_gaussian_cell_discount_taylor_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:17:42.319926+00:00
-- url     : https://prove2.me/submissions/b76122fb-af85-468c-b9ff-fff333b08a6b

import Mathlib
noncomputable section
theorem solution (E F W Wh a b c z Δ v q : ℝ) :
    ((F - E) * W + F * (Wh - W)) -
      E * (a * z + (b / 2) * (z ^ 2 - Δ * v)) -
      Δ * E * (a * c + (b / 2) * v - q * W) =
    (F - E + q * Δ * E) * W +
      (F - E) * (Wh - W) +
      E * (Wh - W - a * (z + c * Δ) -
        (b / 2) * (z + c * Δ) ^ 2) +
      E * b * (c * Δ * z + c ^ 2 * Δ ^ 2 / 2) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
