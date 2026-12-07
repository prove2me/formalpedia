-- Prove2me | solution 1 for GlobalTheory.LvT.TrueStep0.rep_eCls0_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:19.919239+00:00
-- url     : https://prove2.me/submissions/79714f9a-7d58-496d-bc7b-69aabae150fb

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumns
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_corresponding_representatives_same_deco
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (hI : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι) (c' : (I.stp u a 0).Cl) :
    ((I.stp u I.mu0 0).rep ((I.eCls0 l u a).symm c')).1.1.deco = ((I.stp u a 0).rep c').1.1.deco := by
  conv_rhs => rw [← (I.eCls0 l u a).apply_symm_apply c']
  exact (stepZero_corresponding_representatives_same_deco hI u a _ _).symm
end GlobalTheory.LvT.TrueStep0
