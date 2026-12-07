-- Prove2me | solution 1 for GlobalTheory.FinPtUnique.eq_of_isFinPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:47:42.476145+00:00
-- url     : https://prove2.me/submissions/067dd968-8284-4bbc-83db-68bb68d689b7

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_0c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteRealPointsCommute
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfIsFiniteAdelicPointSame
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1a.hex_d3.Thm_GlobalTheory_FinRealComm_GA_ext_inf_fin
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPtUnique
namespace GlobalTheory.FinPtUnique
theorem _root_.solution : ∀ {D : D7} (V : HSp D) {n : ℕ} (g g' : GA D V) (x : Formalism.MainNotions.StandardLatticesGL3.GA D n),
    IsFinPt V g x → IsFinPt V g' x → g = g' := by
  intro D V n g g' x ⟨hg, e, he⟩ ⟨hg', e', he'⟩
  apply GlobalTheory.FinRealComm.GA_ext_inf_fin V
  · have h1 : infHom V g = 1 := hg
    have h2 : infHom V g' = 1 := hg'
    rw [h1, h2]
  · apply Units.ext
    apply Matrix.ext
    intro i j
    apply (GlobalTheory.LFun.finAdEquiv D.host.F D.host.E).injective
    rw [he i j, he' i j]
end GlobalTheory.FinPtUnique
