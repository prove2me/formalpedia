-- Prove2me | solution 1 for GlobalTheory.Mean4O.norm_le_of_supAbs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:45:02.145303+00:00
-- url     : https://prove2.me/submissions/cb18aa32-566f-4ccc-afe2-a230a8c975c6

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution {D : D7} (Y : ShimX D.what₂.Tau) (u : Wt Y) (L : ℝ) (h : supAbs Y u ≤ L) : ‖u‖ ≤ L := by
  have h0 : 0 ≤ supAbs Y u := Real.iSup_nonneg fun _ => abs_nonneg _
  have hL : 0 ≤ L := h0.trans h
  refine (pi_norm_le_iff_of_nonneg hL).2 fun τ => (pi_norm_le_iff_of_nonneg hL).2 fun i => ?_
  refine le_trans ?_ h
  exact le_ciSup (f := fun x : Rt D.what₂.Tau Y.N => |u x.1 x.2|) (Set.finite_range _).bddAbove (τ, i)
end GlobalTheory.Mean4O
