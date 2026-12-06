-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.cl_of_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:09.91958+00:00
-- url     : https://prove2.me/submissions/0227b75f-4277-4903-a7a4-e240f0caf494

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_bf.hex_95.Thm_GlobalTheory_Mem_Col2_ClsZero_cl_eq_iff
import Theorems.hex_a0.hex_99.Thm_GlobalTheory_Mem_Col2_ClsZero_cl_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) (b0 : Idx I.sel (I.tup a) (I.idx a) 0) (b : Idx I.sel (I.tup I.mu0) (I.idx I.mu0) 0)
    (b' : Idx I.sel (I.tup a) (I.idx a) 0) (q : PtAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) u 0) (q' : PtAt B.R I.sel (I.tup a) (I.cst a) u 0)
    (e : q'.1.1.deco = q.1.1.deco) :
    (I.stp u a 0).cl b' q' = I.cl0 u a b0 ((I.stp u I.mu0 0).cl b q) := by
  refine (ClsZero.cl_eq_iff h u a b' b0 q' _).2 ?_
  have e2 := (ClsZero.cl_eq_iff h u I.mu0 _ _ _ _).1 (ClsZero.cl_rep (I.stp u I.mu0 0) ((I.stp u I.mu0 0).cl b q))
  rw [e]
  exact e2.symm
end GlobalTheory.Mem.Col2.TC.StepZero
