-- Prove2me | solution 1 for GlobalTheory.AscFinInhab.mxAt_true_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:01:51.260206+00:00
-- url     : https://prove2.me/submissions/43faf25f-2860-4805-a8c1-0e91cfc93b38

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFinInhab
open scoped Classical
open Topology Metric
variable {D : D7}
namespace GlobalTheory.AscFinInhab
theorem _root_.solution {m n : ℕ} (a : Mx D m n) : MxAt (fun _ => True) a ↔ a.map (infPart D) = 0 := by
  constructor
  · intro h
    ext i j
    exact RingHom.mem_ker.1 (Ideal.mem_inf.1 (h i j)).1
  · intro h i j
    refine Ideal.mem_inf.2 ⟨RingHom.mem_ker.2 (congrFun (congrFun h i) j), Ideal.mem_iInf.2 fun w => ?_⟩
    exact absurd trivial w.2
end GlobalTheory.AscFinInhab
