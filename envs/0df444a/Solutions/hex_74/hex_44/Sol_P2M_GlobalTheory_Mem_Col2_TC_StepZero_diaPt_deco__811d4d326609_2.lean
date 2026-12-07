-- Prove2me | solution 2 for P2M_GlobalTheory_Mem_Col2_TC_StepZero_diaPt_deco__811d4d326609
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:09:08.900113+00:00
-- url     : https://prove2.me/submissions/ff2c8990-1a73-466a-abdb-e7865a3e241f

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_05.hex_ed.Thm_GlobalTheory_LvT_StartTie_dia_deco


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
theorem _root_.solution (u : B.Word) (a : I.ι) (c : (I.stp u a 0).Cl) (P : (I.atIn u a).ST) (q : (Res P.1)ˣ) :
    (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from ((I.atIn u a).A 0).diaPt P q c).1.1.deco =
      DecoSet.dia1 P q (show PtAt B.R I.sel (I.tup a) (I.cst a) u 0 from (I.stp u a 0).rep c).1.1.deco :=
  dia_deco _ P q
end GlobalTheory.Mem.Col2.TC.StepZero
