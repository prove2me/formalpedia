-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.ClsZero.stepZero_corresponding_representatives_same_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:41.388764+00:00
-- url     : https://prove2.me/submissions/6537182f-7d5a-423f-a2bf-445fcae836c4

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Theorems.hex_bf.hex_95.Thm_GlobalTheory_Mem_Col2_ClsZero_cl_eq_iff
import Theorems.hex_a0.hex_99.Thm_GlobalTheory_Mem_Col2_ClsZero_cl_rep
import Theorems.hex_0c.hex_43.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_representative_deco_eq_canonical
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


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
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) (b) (c : (I.stp u I.mu0 0).Cl) :
    ((I.stp u a 0).rep (I.cl0 u a b c)).1.1.deco = ((I.stp u I.mu0 0).rep c).1.1.deco := by
  refine (stepZero_representative_deco_eq_canonical h u a _).trans (Eq.trans ?_ (stepZero_representative_deco_eq_canonical h u I.mu0 c).symm)
  exact (cl_eq_iff h u a (I.cl0 u a b c).1 b ((I.stp u a 0).rep (I.cl0 u a b c))
    (I.pt0 u I.mu0 a ((I.stp u I.mu0 0).rep c))).1 (cl_rep (I.stp u a 0) (I.cl0 u a b c))
end GlobalTheory.Mem.Col2.ClsZero
