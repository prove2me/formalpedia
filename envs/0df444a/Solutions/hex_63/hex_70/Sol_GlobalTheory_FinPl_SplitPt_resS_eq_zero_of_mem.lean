-- Prove2me | solution 1 for GlobalTheory.FinPl.SplitPt.resS_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:01:09.397883+00:00
-- url     : https://prove2.me/submissions/869e17c4-ea52-4cb7-acd1-6ce3c526615d

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_08.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleCharRestrictLocalUnitsResidueChar
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.StepData NumberField
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SplitPt
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FinPl.SplitPt
theorem _root_.solution {PP : Formalism.L2.DIV.Pl D.host.E} {s : Formalism.L2.Herm.intAf D.host.F D.host.E}
    (hs : s ∈ Formalism.L2.DIV.idS D.host.F PP.asIdeal) : Formalism.L2.DIV.resS D.host.F PP s = 0 := by
  have : Formalism.L2.DIV.idS D.host.F PP.asIdeal ≤ RingHom.ker (Formalism.L2.DIV.resS D.host.F PP) :=
    Ideal.map_le_iff_le_comap.2 fun b hb => Ideal.mem_comap.2 ((RingHom.mem_ker).2 (by
      rw [Formalism.L2.DIV.resS_oToS]; exact Ideal.Quotient.eq_zero_iff_mem.2 hb))
  exact (RingHom.mem_ker).1 (this hs)
end GlobalTheory.FinPl.SplitPt
