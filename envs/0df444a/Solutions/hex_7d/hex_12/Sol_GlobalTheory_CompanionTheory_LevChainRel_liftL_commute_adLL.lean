-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevChainRel.liftL_commute_adLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:01:02.346433+00:00
-- url     : https://prove2.me/submissions/9afda0cb-0763-4cef-a8c8-b1232bd817be

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_fb.hex_11.Thm_GlobalTheory_CompanionTheory_LvChain_liftL_annL
import Theorems.hex_45.hex_69.Thm_GlobalTheory_CompanionTheory_LvChain_liftL_creL
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LevChainRel
theorem _root_.solution (T : Module.End ℂ V) (lev : Fin n → ℕ) (s : Bool) (p q : Fin n) :
    Commute (liftL n T : Module.End ℂ (Cq n V)) (adLL lev s p q) := by
  unfold PositivityTheory.RgBcC.RealD.adLL
  refine Commute.sum_right _ _ _ fun l _ => Commute.sum_right _ _ _ fun k _ => ?_
  split_ifs
  · have h1 : Commute (PositivityTheory.RgBcC.RealD.liftL n T : Module.End ℂ (PositivityTheory.RgBcC.RealD.Cq n V)) (PositivityTheory.RgBcC.RealD.creL k) :=
      GlobalTheory.CompanionTheory.LvChain.liftL_creL T k
    have h2 : Commute (PositivityTheory.RgBcC.RealD.liftL n T : Module.End ℂ (PositivityTheory.RgBcC.RealD.Cq n V)) (PositivityTheory.RgBcC.RealD.annL l) :=
      GlobalTheory.CompanionTheory.LvChain.liftL_annL T l
    exact (h1.mul_right h2).smul_right _
  · exact Commute.zero_right _
end GlobalTheory.CompanionTheory.LevChainRel
