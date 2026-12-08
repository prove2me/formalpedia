-- Prove2me | solution 1 for GlobalTheory.SplitCut.eFin_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:59:16.082361+00:00
-- url     : https://prove2.me/submissions/cf8a3d4b-8923-4685-aed9-7117b9e8fc4f

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinPartAlgebraMap
import Definitions.hex_f6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSumFiniteCoordsOfInfinitePartZero
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Theorems.hex_ba.hex_63.Thm_GlobalTheory_LocWeil_PlaceIdem_af_ext
import Theorems.hex_00.hex_d1.Thm_GlobalTheory_LocWeil_PlaceIdem_evalV_single_ne
import Theorems.hex_93.hex_80.Thm_GlobalTheory_LocWeil_PlaceIdem_evalV_single_same
import Theorems.hex_5d.hex_7f.Thm_GlobalTheory_SplitCoord_evalV_single_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitCut
variable {D : D7}
open GlobalTheory.LocWeil.PlaceIdem
namespace GlobalTheory.SplitCut
theorem _root_.solution (v : Pl D) : eFin D.host.F v * eFin D.host.F v = eFin D.host.F v := by
  refine Prod.ext (mul_zero _) ?_
  change singleV D.host.F v 1 * singleV D.host.F v 1 = singleV D.host.F v 1
  refine af_ext _ fun u => ?_
  rw [map_mul]
  by_cases hu : u = v
  · subst hu; rw [evalV_single_same, mul_one]
  · rw [evalV_single_ne _ hu, mul_zero]
end GlobalTheory.SplitCut
