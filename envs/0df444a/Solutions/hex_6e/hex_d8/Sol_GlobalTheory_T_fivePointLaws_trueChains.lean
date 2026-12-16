-- Prove2me | solution 1 for GlobalTheory.T.fivePointLaws_trueChains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:12.984094+00:00
-- url     : https://prove2.me/submissions/9d0ecb28-911c-4d18-9ce3-05090702ec92

import Mathlib
import Definitions.hex_67.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChains
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChainsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_93.hex_b2.Thm_GlobalTheory_LvT_Built_TrueLaws_laws_true_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X), I.Ok → I.JetsIn → ∀ (l : I.Laws) (l0 : I.Law0 l) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι), ∃ Bd : Built.Dat (I.rec7 l Z) u, Bd.ch = tw (I.tw l l0 Z) u a ∧ (∀ i, i ≤ (I.rec7 l Z).R.m → Nonempty (Split (Bd.J.A i) Bd.J.T)) ∧ Bd.Sees ∧ (∀ i, i < (I.rec7 l Z).R.m → ∃ k : Bd.Ker i, Dat.KerEq k ∧ Dat.KerDil k ∧ Dat.KerUK k ∧ Dat.KerBar k ∧ Dat.KerP k) ∧ Bd = dat I l Z u a := by
  first | exact @GlobalTheory.LvT.Built.TrueLaws.laws_true_fam | exact GlobalTheory.LvT.Built.TrueLaws.laws_true_fam | (intros; apply GlobalTheory.LvT.Built.TrueLaws.laws_true_fam <;> assumption)
end _root_.GlobalTheory.T
