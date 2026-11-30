-- Prove2me | solution 1 for Nikodym.LowerBound.sum_jetDim_le_hilbert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:30:43.018348+00:00
-- url     : https://prove2.me/submissions/b0340e16-b03a-4d7f-b14e-95b3114f1c00

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Theorems.hex_07.hex_93.Thm_Nikodym_LowerBound_map_restrictionSpace_gridJetsLinearMap_eq_top
import Theorems.hex_46.hex_5a.Thm_Nikodym_LowerBound_finrank_pi_jetSpace

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution :
    ∑ x : Fin d → F, jetDim I (liftPt x) r ≤
      hilbert I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)) := by
  rw [← finrank_pi_jetSpace, hilbert, ← finrank_top K,
    ← map_restrictionSpace_gridJetsLinearMap_eq_top F I r]
  exact Submodule.finrank_map_le _ _
end Nikodym.LowerBound
