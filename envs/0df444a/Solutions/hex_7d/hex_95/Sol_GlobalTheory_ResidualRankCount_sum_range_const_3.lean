-- Prove2me | solution 3 for GlobalTheory.ResidualRankCount.sum_range_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:15:42.885487+00:00
-- url     : https://prove2.me/submissions/dcac9d50-cb9d-4179-82e6-6de67204fa80

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrrTransferAbsIrrStatement
import Definitions.hex_28.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsSide
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
import Definitions.hex_3d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCountOfSsRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.ResidualRankCount
theorem solution {M : Type} [AddCommMonoid M] (x : M) : ∀ d : ℕ,
    ((List.range d).map fun _ => x).sum = d • x
  := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold List.range; try unfold map; try unfold sum; first | rfl | omega | ring | norm_num | simp_all | grind)
