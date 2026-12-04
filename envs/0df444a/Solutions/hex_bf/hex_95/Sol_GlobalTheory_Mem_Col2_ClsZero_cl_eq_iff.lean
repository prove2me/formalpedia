-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ClsZero.cl_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:32.593005+00:00
-- url     : https://prove2.me/submissions/820fd342-16f2-4370-8343-83ad07202516

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Theorems.hex_ce.hex_9c.Thm_GlobalTheory_Mem_Col2_ClsZero_orb_iff
import Theorems.hex_1e.hex_f1.Thm_GlobalTheory_Mem_Col2_ClsZero_levelTypePrimes_stepZero_eq_colLev
import Theorems.hex_e7.hex_cb.Thm_GlobalTheory_Mem_Col2_ClsZero_chartIndexLevelTwistPrimes_stepZero_eq_top
import Theorems.hex_02.hex_fe.Thm_GlobalTheory_Mem_Col2_ClsZero_ys0
import Theorems.hex_88.hex_16.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_chartIndex_subsingleton
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ClsZero
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.Mem.Col2.ClsZero
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) (b b' : Idx I.sel (I.tup a) (I.idx a) 0) (p p' : PtAt B.R I.sel (I.tup a) (I.cst a) u 0) :
    (I.stp u a 0).cl b p = (I.stp u a 0).cl b' p' ↔ canon (colLev I.Ch 0) p.1.1.deco = canon (colLev I.Ch 0) p'.1.1.deco := by
  obtain rfl := stepZero_chartIndex_subsingleton h a b b'
  rw [← orb_iff (colLev I.Ch 0) _ _ (levelTypePrimes_stepZero_eq_colLev h a b) _ (chartIndexLevelTwistPrimes_stepZero_eq_top h a b) (ys0 a) p' p]
  constructor
  · intro e
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj e).2)
  · intro e
    exact congrArg (Sigma.mk b) (Quotient.sound e)
end GlobalTheory.Mem.Col2.ClsZero
