-- Prove2me | solution 1 for O3.minimizerDistance_nonneg_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:28.510805+00:00
-- url     : https://prove2.me/submissions/a03b4e77-c79d-47ce-9baf-506a774ad0cb

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {p : ℝ}
    {f : Point d → ℝ} {x0 : Point d}
    (hmin_nonempty : (MinimizerSet f).Nonempty) :
    0 ≤ minimizerDistance p f x0 := by
  let distances : Set ℝ :=
    (fun x : Point d ↦ lpNorm p (x - x0)) '' MinimizerSet f
  have hdistances : distances.Nonempty := hmin_nonempty.image _
  change 0 ≤ sInf distances
  apply le_csInf hdistances
  intro r hr
  rcases hr with ⟨x, _, rfl⟩
  exact lpNorm_nonneg _ _
end O3
