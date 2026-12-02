-- Prove2me | solution 1 for DeGiorgi.inv_moserExponentSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:41:39.019465+00:00
-- url     : https://prove2.me/submissions/f307c31b-98e6-489c-a726-020739fc9acf

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_06.hex_27.Thm_DeGiorgi_moserDecayRatio_eq_inv_moserChi

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    1 / moserExponentSeq d p₀ n = moserDecayRatio d ^ n / p₀ := by
  rw [moserExponentSeq]
  have hp₀_ne : p₀ ≠ 0 := hp₀.ne'
  have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
  have hchi_ne : moserChi d ≠ 0 := hchi_pos.ne'
  have hq_eq : moserDecayRatio d ^ n = (moserChi d ^ n)⁻¹ := by
    rw [moserDecayRatio_eq_inv_moserChi (d := d) hd, inv_pow]
  rw [hq_eq]
  field_simp [hp₀_ne, pow_ne_zero n hchi_ne]
end DeGiorgi
