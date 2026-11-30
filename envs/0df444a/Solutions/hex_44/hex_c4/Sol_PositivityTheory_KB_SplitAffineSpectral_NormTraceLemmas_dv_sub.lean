-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.dv_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:54.315724+00:00
-- url     : https://prove2.me/submissions/142527bd-7072-4122-a3a4-bbd2aa1b685d

import Definitions.hex_19.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreDefs
import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_RowExact
import Theorems.hex_ff.hex_c8.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_dc_sub
import Theorems.hex_f2.hex_a2.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_dc_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
variable {P Q : Type} [Group P] [Group Q]
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
theorem _root_.solution {a b : ℕ} (F G : Bi P Q a (b + 1)) : dv (F - G) = dv F - dv G := by
  funext x y
  exact congrFun (dc_sub (F x) (G x)) y
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
