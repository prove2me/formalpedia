-- Prove2me | solution 1 for GlobalTheory.LocFrame.psiBes_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:52:55.153438+00:00
-- url     : https://prove2.me/submissions/f051b945-fa8c-42f3-9093-c77126c0e8f2

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_47.hex_86.Thm_GlobalTheory_LocFrame_isHermitianAuxiliaryVectorSystem_besselVectors
import Theorems.hex_4e.hex_00.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_trace_sum
import Theorems.hex_29.hex_ee.Thm_GlobalTheory_LocFrame_simpleSum_eq_sum_hA
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N embX)
open Finset (range)
variable {V X : HSp D} {τ : D.host.E →ₐ[D.host.F] Fv D.host.F v} {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
  {jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E} {a : ℕ → Fin V.rank → D.host.E}
  {γ : LatFrame (Fv D.host.F v) n (Fin X.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)}
  {κ : ℕ → D.host.E} {t : ℕ → Fv D.host.F v}
variable (ψ : AddChar (AF D.host.F) ℂ) {V₀ A L : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L)
  {ζ : Fin L.rank → D.host.E}
namespace GlobalTheory.LocFrame
theorem _root_.solution (hζ : IsLineVec L ζ) {γ : LatFrame (Fv D.host.F v) n (Fin A.rank)} (hc : c = 2 * ρ + 1)
    (hβ : IsScaled V A τ (d.i₀ * o.iA) (besselAuxiliaryVectors d (vecB o ζ)) γ β t) {p : ℕ} {g : GL (n ⊕ Fin c) (Fv D.host.F v)}
    (hg : g ∈ N _ n c p) : psiBes ψ d 1 (vecB o ζ) (locGL V τ β g) =
      psiV _ ψ v (∑ i ∈ range (c - 1), τ (coef (ρ + 1) (-hQ L ζ ζ) i) * t i / t (i + 1) * ent g i) := by
  subst hc
  rw [psiBes, map_one, one_mul, simpleSum_eq_sum_hA, psiE, (isHermitianAuxiliaryVectorSystem_besselVectors d o hζ).trace_sum hβ hg (by omega),
    show 2 * ρ + 1 - 1 = ρ + ρ by omega, Finset.sum_range_add, Nat.add_sub_cancel, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (fun x => ψ (atPlace v x)) (congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun i hi => ?_))
  · have := Finset.mem_range.1 hi
    rw [coef, if_neg (by omega), if_pos (by omega)]
  · rw [coef, if_neg (show ¬ ρ + i + 1 < ρ + 1 by omega)]
    by_cases h : i = 0
    · rw [if_pos (by omega), if_pos (by omega), map_neg]; ring
    · rw [if_neg (by omega), if_neg (by omega), map_neg]; ring
end GlobalTheory.LocFrame
