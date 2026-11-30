-- Prove2me | solution 1 for noncompact_iio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:42:07.889717+00:00
-- url     : https://prove2.me/submissions/ccc5708d-6f4f-4cfb-91a1-86fcac4e0969

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
import Theorems.hex_c7.hex_b4.Thm_P2M_noncompact_iio__504c49bd13f2

set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
theorem _root_.solution (x : NNReal) (hx : 0 < x) : ¬ CompactSpace (Set.Iio x) := by
  have h:= noncompact_iio' x hx
  exact not_compactSpace_iff.mpr h
