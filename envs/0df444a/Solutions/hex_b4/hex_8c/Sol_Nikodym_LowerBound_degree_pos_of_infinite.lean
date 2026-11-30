-- Prove2me | solution 1 for Nikodym.LowerBound.degree_pos_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:00:42.834181+00:00
-- url     : https://prove2.me/submissions/568c73de-ff4e-4993-92f3-2d3d4ef99a79

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Theorems.hex_85.hex_73.Thm_Nikodym_LowerBound_eventually_sum_choose_le_hilbert
import Theorems.hex_2e.hex_41.Thm_Nikodym_LowerBound_degree_pos_of_eventually_bounds
import Theorems.hex_5a.hex_d3.Thm_Nikodym_LowerBound_exists_hilbert_bounds


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable [Infinite K]
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    0 < degree I := by
  obtain ⟨Δ, e, hΔ, hlow, hup⟩ := exists_hilbert_bounds I
  exact degree_pos_of_eventually_bounds hΔ (eventually_sum_choose_le_hilbert hlow)
    (Filter.Eventually.of_forall hup)
end Nikodym.LowerBound
