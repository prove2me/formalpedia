-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Col2_TC_StepZero_upPt_deco__6e63d8b80c08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:07.842407+00:00
-- url     : https://prove2.me/submissions/c9df0c1b-a19e-443c-b1b5-d256cea37eec

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_f1.hex_8f.Thm_GlobalTheory_Mem_Col2_TC_StepZero_up_deco_of
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up
import Theorems.hex_3b.hex_06.Thm_GlobalTheory_LvT_StartTie_up_deco
import Theorems.hex_59.hex_26.Thm_GlobalTheory_Mem_Col2_DilFv_fv_mk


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
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (u : B.Word) (a : I.ι) (hA : ((I.atIn u a).A 0).Ok (I.atIn u a).T) (hT : ((I.atIn u a).A 0).Tied (I.atIn u a).T)
    (c : (I.stp u a 0).Cl) (P : (I.atIn u a).ST) (x : ((I.atIn u a).A 0).lv P c) (h1 : ((I.atIn u a).A 0).fv P c x = 1) :
    (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from ((I.atIn u a).A 0).upPt P c x).1.1.deco =
      (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from (I.stp u a 0).rep c).1.1.deco.up P ((B.T u : ℕ) : 𝓞 B.fields.E)
        ((Quotient.out x : ((I.atIn u a).A 0).N c.1 ((I.stp u a 0).rep c)) : Fin (B.R.N 0) → B.fields.E) := by
  have hx0 : (Submodule.Quotient.mk (Quotient.out x) : ((I.atIn u a).A 0).lv P c) = x := Quotient.out_eq x
  have h2 := DilFv.fv_mk _ hA P c (Quotient.out x)
  rw [hx0, h1] at h2
  exact up_deco_of _ P _ _ fun _ => by
    have h3 := congrArg Deco.N (hT.up_deco c.1 _ P _ (Quotient.out x).2 h2.symm)
    exact h3
end GlobalTheory.Mem.Col2.TC.StepZero
