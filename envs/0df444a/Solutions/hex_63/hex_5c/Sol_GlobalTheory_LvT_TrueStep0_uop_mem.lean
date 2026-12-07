-- Prove2me | solution 1 for GlobalTheory.LvT.TrueStep0.uop_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:57:25.696398+00:00
-- url     : https://prove2.me/submissions/d68ba5dd-5d38-466a-94a8-bba8cf423db6

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumns
import Theorems.hex_8b.hex_f8.Thm_GlobalTheory_LvT_TrueStep0_uop_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d2.hex_37.Thm_GlobalTheory_LvT_UKS_ExtIn_mem_Fi
import Theorems.hex_9d.hex_e5.Thm_GlobalTheory_Mem_Col2_DiaStab_mem_Fi
import Theorems.hex_08.hex_0f.Thm_GlobalTheory_Mem_Col2_DiaStab_tr_mem
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_Mem_Col2_Law_mem_Fi
import Theorems.hex_55.hex_8b.Thm_GlobalTheory_Mem_Col2_Law_tr_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TrueStep0
open GlobalTheory.LvT.StartTie GlobalTheory.Mem.Col2.ClsZero
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.LvT.TrueStep0
theorem _root_.solution (l : I.Laws) (l0 : I.Law0 l) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι)
    (v : (tw (I.tw l l0 Z) u a).A.vT) {φ : Fn (tw (I.tw l l0 Z) u a) 0} (hφ : φ ∈ (tw (I.tw l l0 Z) u a).fm.Fi 0) :
    Uop (tw (I.tw l l0 Z) u a) 0 v φ ∈ (tw (I.tw l l0 Z) u a).fm.Fi 0 := by
  erw [uop_apply]
  exact DiaStab.mem_Fi _ B.fields.emb B.embLL _ (l.lev u a).free0 _ fun _ => Submodule.sum_mem _ fun _ _ =>
    DiaStab.tr_mem _ B.fields.emb B.embLL _ _ _ (hφ _).1
end GlobalTheory.LvT.TrueStep0
