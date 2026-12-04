-- Prove2me | solution 1 for GlobalTheory.FunObj.GivenAdm.CongM.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:16:39.422557+00:00
-- url     : https://prove2.me/submissions/d5c32ea7-9d00-45ce-afd8-7df1743f8005

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FunObj.GivenAdm
namespace CongM
theorem _root_.solution {a b : Type*} {c : kˣ} {X Y : Matrix a b k} (h : CongM c X) (h' : CongM c Y) : CongM c (X + Y) :=
  fun i j => Valuation.map_add_le _ (h i j) (h' i j)
end CongM
end GlobalTheory.FunObj.GivenAdm
