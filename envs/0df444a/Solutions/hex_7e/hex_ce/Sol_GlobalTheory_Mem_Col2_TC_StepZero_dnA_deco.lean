-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.dnA_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:18:53.14466+00:00
-- url     : https://prove2.me/submissions/783640fe-27eb-4329-91ef-204f5d06de0e

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_92.hex_aa.Thm_GlobalTheory_Mem_Col2_TC_StepZero_dn_cast
import Theorems.hex_9f.hex_25.Thm_P2M_GlobalTheory_Mem_Col2_TC_StepZero_dnPt_deco__bce88be69305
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
theorem _root_.solution (v : (I.atIn u a).ST) (c : (I.stp u I.mu0 0).Cl) (g : Module.Dual (Res v.1) (((I.atIn u a).A 0).lk v (I.eCls0 l u a c)))
    (g' : Module.Dual (Res v.1) (((I.atIn u I.mu0).A 0).lk v c)) (hg : ∀ x, g x = g' (eLkA I hOk l u a v c x)) :
    (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from ((I.atIn u a).A 0).dnPt v (I.eCls0 l u a c) g).1.1.deco =
      (show PtAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) u 0 from ((I.atIn u I.mu0).A 0).dnPt v c g').1.1.deco :=
  (dnPt_deco' I u a ((l.lev u a).tied 0) _ v g).trans ((dn_cast (rep_eCls0 I hOk l u a c) v g g' hg).trans
    (dnPt_deco' I u I.mu0 ((l.lev u I.mu0).tied 0) c v g').symm)
end GlobalTheory.Mem.Col2.TC.StepZero
