-- Prove2me | solution 1 for Eden.asymptoticDimension_second_unit_circle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:20:15.0325+00:00
-- url     : https://prove2.me/submissions/2d5319e3-624b-41b9-b6c8-2ee2ee247d92

import Definitions.hex_f4.hex_bf.Def_Eden_PeriodicSets
import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
import Definitions.hex_3f.hex_e1.Def_Eden_FiniteTimeKaplanYorke
import Definitions.hex_6a.hex_e8.Def_Eden_PeriodicDimensions
import Theorems.hex_58.hex_85.Thm_Eden_descending_radiusPairSpectrum_zero_one
import Theorems.hex_f6.hex_59.Thm_Eden_kaplanYorkeDimension_zero_one
import Theorems.hex_e3.hex_26.Thm_Eden_lyapunovExponent_eq_radiusPairSpectrum


set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c)
    {p : PhaseSpace} (hp : p ∈ secondCircle 1) : asymptoticDimension c p = 3 := by
  rw [asymptoticDimension, lyapunovExponent_eq_radiusPairSpectrum, hp.1, hp.2.1]
  norm_num [limitingSquaredRadius]
  rw [descending_radiusPairSpectrum_zero_one hc, kaplanYorkeDimension_zero_one hc]
end Eden
