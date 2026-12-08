-- Prove2me | solution 1 for GlobalTheory.Unf.EvalCont.tame_evalBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:37.808623+00:00
-- url     : https://prove2.me/submissions/ce7ba742-f6e7-4d30-8761-13b18089b531

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegrand
import Theorems.hex_87.hex_5a.Thm_GlobalTheory_Unf_EvalCont_Tame_comp
import Theorems.hex_e1.hex_9f.Thm_GlobalTheory_Unf_EvalCont_tame_om
import Theorems.hex_ed.hex_5d.Thm_GlobalTheory_Unf_EvalCont_tame_mixS
import Theorems.hex_69.hex_65.Thm_GlobalTheory_Unf_EvalCont_tame_mixT
import Theorems.hex_76.hex_08.Thm_GlobalTheory_Unf_EvalCont_firstCountable_GA
import Theorems.hex_03.hex_8e.Thm_GlobalTheory_Unf_EvalCont_continuous_embL
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_MixModel_HypDec_continuous_embed
import Theorems.hex_13.hex_0e.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_mem_rationalPoints
import Theorems.hex_9a.hex_e6.Thm_GlobalTheory_MixModel_OrthDec_emb_mem_GQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.EvalCont
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)
namespace GlobalTheory.Unf.EvalCont
theorem _root_.solution {Φ : WO B.V J.W → ℂ} (hΦ : IsThetaFunO ψ B.V J.W Φ) :
    Tame fun (h : GA D J.W) (q : (GA D B.A × GA D J.W₀) × WO B.V₀ J.W₀) =>
      evalBF s (s.om (embA B.d B.o q.1.1, J.d.emb0 q.1.2 * h) Φ) q.2 := by
  have := firstCountable_GA B.A
  have := firstCountable_GA J.W
  have := firstCountable_GA J.W₀
  have t0 := tame_om s.weil hΦ B.cpt J.cpt (embA B.d B.o) J.d.emb0 (B.d.continuous_embed.comp (continuous_embL B))
    J.d.continuous_embed (fun γ hγ => B.d.wittDecomp_anisotropicEmbedding_mem_rationalPoints (B.o.emb_mem_GQ hγ (one_mem _))) (fun γ hγ => J.d.wittDecomp_anisotropicEmbedding_mem_rationalPoints hγ)
  exact tame_mixT s.weil.std J.d s.vT _ (F := fun h (q : GA D B.A × GA D J.W₀) => B.d.mixS J.W ψ s.vS.μ s.vS.𝓕
      (s.om (embA B.d B.o q.1, J.d.emb0 q.2 * h) Φ) (xZero J.d))
      (tame_mixS s.weil.std B.d s.vS _ (F := fun h (q : GA D B.A × GA D J.W₀) =>
        s.om (embA B.d B.o q.1, J.d.emb0 q.2 * h) Φ) t0)
end GlobalTheory.Unf.EvalCont
