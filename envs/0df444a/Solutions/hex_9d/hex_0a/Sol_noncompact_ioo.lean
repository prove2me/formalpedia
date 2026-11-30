-- Prove2me | solution 1 for noncompact_ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:42:17.047884+00:00
-- url     : https://prove2.me/submissions/374203f0-ee63-4661-b258-d95a063b7b59

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
import Theorems.hex_96.hex_bf.Thm_P2M_noncompact_ioo__074fa00cc2fe

set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
theorem _root_.solution (x y : NNReal) (hxy : x < y) : ¬ CompactSpace (Set.Ioo x y) := by
  have h := noncompact_ioo' x y hxy
  exact not_compactSpace_iff.mpr h
