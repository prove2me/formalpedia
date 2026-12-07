-- Prove2me | solution 1 for PositivityTheory.ThKW.PhaseFourierInjectivity.periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:45.252034+00:00
-- url     : https://prove2.me/submissions/304d6bbf-f5b2-4e94-b1bf-a56698d811b9

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_1c.hex_75.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SetIntegralAddRight
import Definitions.hex_b5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralCompAut
import Definitions.hex_4f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatricesDiscreteCocompactAdelicMatrixSpaStatement
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Periodic
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_74.hex_6c.Thm_GlobalTheory_SplitLagrF_dC_mul_ratWF
import Theorems.hex_28.hex_74.Thm_GlobalTheory_SplitLagrF_symplOHF_dC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.PhaseFourierInjectivity
open PositivityTheory.ThKW.ModulusFactorDefinition
namespace PositivityTheory.ThKW.PhaseFourierInjectivity
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
    {f : WOF F E nS (nT + nT) → ℂ} (hf : IsThetaFunOF σ JS (GlobalTheory.WeilSchrodinger.DblTargetF.dblG JT) ξ₀ ψ f) :
    ∀ γ ∈ ratLF F E nS nT, ∀ v : WOF F E nS nT,
      f (dC (AF F ⊗[F] E) nT * (γ + v)) = f (dC (AF F ⊗[F] E) nT * v) := by
  rintro _ ⟨γ, rfl⟩ v
  show f (GlobalTheory.SplitLagrF.dC F E nT * ((ratWF γ : WOF F E nS nT) + v)) = f (GlobalTheory.SplitLagrF.dC F E nT * v)
  have hq := hf.quasi (GlobalTheory.LagrThetaInv.dC E nT * γ) (GlobalTheory.SplitLagrF.dC F E nT * v)
  rw [← GlobalTheory.SplitLagrF.dC_mul_ratWF, GlobalTheory.SplitLagrF.symplOHF_dC, neg_zero, AddChar.map_zero_eq_one, one_mul] at hq
  rw [Matrix.mul_add, hq]
end PositivityTheory.ThKW.PhaseFourierInjectivity
