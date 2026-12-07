-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.dilTA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:19:09.273005+00:00
-- url     : https://prove2.me/submissions/144f6a27-1a49-4bd6-bf12-daf6138839d2

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_Mem_Col2_TC_StepZero_tr_of_deco
import Theorems.hex_95.hex_19.Thm_GlobalTheory_Mem_Col2_TC_StepZero_diaA_deco
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
include hOk
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (v : (I.atIn u a).ST) (q : (Res v.1)ˣ) (c : (I.stp u I.mu0 0).Cl) :
    (I.stp u a 0).trTo B.fields.emb B.embLL (I.eCls0 l u a c).1 (((I.atIn u a).A 0).diaPt v q (I.eCls0 l u a c)) =
      (I.stp u I.mu0 0).trTo B.fields.emb B.embLL c.1 (((I.atIn u I.mu0).A 0).diaPt v q c) :=
  tr_of_deco hOk u a (l.lev u I.mu0).free0 _ _ _ _ (diaA_deco I hOk l u a v q c) B.embLL
end GlobalTheory.Mem.Col2.TC.StepZero
