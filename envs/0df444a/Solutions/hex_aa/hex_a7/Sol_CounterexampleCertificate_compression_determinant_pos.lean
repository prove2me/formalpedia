-- Prove2me | solution 1 for CounterexampleCertificate.compression_determinant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:52:35.243665+00:00
-- url     : https://prove2.me/submissions/76a6d719-b79d-4eff-9be1-e098bf846993

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Theorems.hex_6c.hex_48.Thm_CounterexampleCertificate_denominator_pos
public import Theorems.hex_21.hex_81.Thm_CounterexampleCertificate_determinant_numerator_pos

set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate
namespace CounterexampleCertificate
theorem _root_.solution (s : ℝ) (hs : 3 ≤ s) :
    0 < 2 * s * ((114 * s - 6) / (37 * s - 1)) -
      3 / (37 * s - 1) := by
  have hd := denominator_pos s hs
  have hn := determinant_numerator_pos s hs
  have he :
      2 * s * ((114 * s - 6) / (37 * s - 1)) -
        3 / (37 * s - 1) =
      (228 * s ^ 2 - 12 * s - 3) / (37 * s - 1) := by
    field_simp [ne_of_gt hd]
    <;> ring
  rw [he]
  exact div_pos hn hd
end CounterexampleCertificate
