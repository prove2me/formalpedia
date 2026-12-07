-- Prove2me | solution 1 for GlobalTheory.LvT.Built.TrueLaws.kerDil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:37.029482+00:00
-- url     : https://prove2.me/submissions/af4d0fb6-1e44-4ed2-9788-b149f0e3f4a0

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_0d.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRecordDat
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JetsAllOfColIn
import Definitions.hex_ef.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OffOfNotMem
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Definitions.hex_c5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DecoratedLatticePointMoveDiamond
import Definitions.hex_11.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SameOfAbove
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Theorems.hex_63.hex_27.Thm_GlobalTheory_LvT_Built_TrueLaws_isTerm
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_d0.hex_65.Thm_GlobalTheory_LvT_Built_kAt_dia


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2
open _root_.Formalism.L2.Col
attribute [local instance] GlobalTheory.LvT.Built.TrueLaws.starHost
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
namespace GlobalTheory.LvT.Built.TrueLaws
theorem _root_.solution (h : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) {i : ℕ} (hi : i < B.R.m) :
    Dat.KerDil (B := dat I l Z u a) (i := i) (kAt (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u i) := by
  obtain ⟨hX, hPr, -⟩ := base_fields_primes_ok B X
  intro b b' d d' P c
  exact kAt_dia B.fields (B.primes X) B.R B.wts I.Ch I.sel I.S (I.tup a) (I.cst a) (I.idx a) I.glob (B.R.m - 2) u i hX hPr h.sel_ok (h.T_mem u)
    (h.idx_ok a) (I.Tp a) I.A (isTerm h u a hi) b b' d d' P c
end GlobalTheory.LvT.Built.TrueLaws
