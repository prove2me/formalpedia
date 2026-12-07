-- Prove2me | solution 1 for GlobalTheory.T.trueChainKernel_eq_pointKernel_at_representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:01:40.950028+00:00
-- url     : https://prove2.me/submissions/7b94d460-187c-4f7c-aba3-eb96f8ee3a04

import Mathlib
import Definitions.hex_ee.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelEqPointKernelAtRepresentatives
import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelEqPointKernelAtRepresentativesStatement
import Theorems.hex_37.hex_74.Thm_GlobalTheory_LvT_Built_TrueLaws_kmap_dat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X), I.Ok → I.JetsIn → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G).VecP I.chi → ∀ (u : B.Word) (a : I.ι) (i : ℕ), i < B.R.m → ∀ c c' F, (dat I l Z u a).ch.C.Kmap i c c' ((dat I l Z u a).ev i F) = (dat I l Z u a).ev (i + 1) (kAt (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u i c.1 c'.1 (((dat I l Z u a).I.S i).rep c) (((dat I l Z u a).I.S (i + 1)).rep c') F) := by
  first | exact @GlobalTheory.LvT.Built.TrueLaws.kmap_dat | exact GlobalTheory.LvT.Built.TrueLaws.kmap_dat | (intros; apply GlobalTheory.LvT.Built.TrueLaws.kmap_dat <;> assumption)
end _root_.GlobalTheory.T
