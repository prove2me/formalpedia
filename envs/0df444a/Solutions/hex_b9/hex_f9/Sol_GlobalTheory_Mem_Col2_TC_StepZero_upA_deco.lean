-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.upA_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:09.145855+00:00
-- url     : https://prove2.me/submissions/b639572a-a76c-4994-935d-7de709d7e867

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_05.hex_fe.Thm_GlobalTheory_Mem_Col2_TC_StepZero_up_cast
import Theorems.hex_b1.hex_0e.Thm_P2M_GlobalTheory_Mem_Col2_TC_StepZero_upPt_deco__6e63d8b80c08
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_Mem_Col2_TC_StepZero_fvA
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (v : (I.atIn u a).ST) (c : (I.stp u I.mu0 0).Cl) (x : ((I.atIn u a).A 0).lv v (I.eCls0 l u a c))
    (h1 : ((I.atIn u a).A 0).fv v (I.eCls0 l u a c) x = 1) :
    (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from ((I.atIn u a).A 0).upPt v (I.eCls0 l u a c) x).1.1.deco =
      (show PtAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) u 0 from ((I.atIn u I.mu0).A 0).upPt v c (eLvA I hOk l u a v c x)).1.1.deco := by
  have h1' : ((I.atIn u I.mu0).A 0).fv v c (eLvA I hOk l u a v c x) = 1 := (fvA I hOk l u a v c x).symm.trans h1
  exact (upPt_deco' I u a ((l.lev u a).lev 0) ((l.lev u a).tied 0) _ v x h1).trans ((up_cast (rep_eCls0 I hOk l u a c) v _ x).trans
    (upPt_deco' I u I.mu0 ((l.lev u I.mu0).lev 0) ((l.lev u I.mu0).tied 0) c v _ h1').symm)
end GlobalTheory.Mem.Col2.TC.StepZero
