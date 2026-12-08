-- Prove2me | solution 1 for GlobalTheory.LocFrame.exists_isBesFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:59:28.829245+00:00
-- url     : https://prove2.me/submissions/b89a43c8-abf3-44ce-9aee-4ebce65a57be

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
import Theorems.hex_76.hex_6b.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_exists_isScaled
import Theorems.hex_5c.hex_52.Thm_GlobalTheory_LocFrame_coef_ne_zero
import Theorems.hex_47.hex_86.Thm_GlobalTheory_LocFrame_isHermitianAuxiliaryVectorSystem_besselVectors
import Theorems.hex_96.hex_bc.Thm_GlobalTheory_LocFrame_normScale_succ
import Theorems.hex_8f.hex_70.Thm_GlobalTheory_LocFrame_normScale_ne_zero
import Theorems.hex_75.hex_87.Thm_GlobalTheory_LocFrame_isBesFrame_of_scale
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
open GlobalTheory.RootEx (N)
open Finset (range)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable {V X : HSp D} {τ : D.host.E →ₐ[D.host.F] Fv D.host.F v}
  {jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E} {a : ℕ → Fin V.rank → D.host.E}
  {γ : LatFrame (Fv D.host.F v) n (Fin X.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)}
  {κ t : ℕ → Fv D.host.F v} {ψ : AddChar (AF D.host.F) ℂ} (hψ : ∀ x, ‖ψ x‖ = 1) {θ : Fv D.host.F v}
  {U : Subgroup (GL (n ⊕ Fin c) (Fv D.host.F v))} {χ : GA D V → ℂ}
variable {V₀ A L L' : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L) {ζ : Fin L.rank → D.host.E}
variable {γ : LatFrame (Fv D.host.F v) n (Fin A.rank)}
namespace GlobalTheory.LocFrame
theorem _root_.solution (hζ : IsLineVec L ζ) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) (hθ : θ ≠ 0)
    (γ : LatFrame (Fv D.host.F v) n (Fin A.rank)) {t₀ : Fv D.host.F v} (h₀ : t₀ ≠ 0) :
    ∃ β : LatFrame (Fv D.host.F v) (n ⊕ Fin (2 * ρ + 1)) (Fin V.rank), IsBesFrame ψ d o ζ (locChar ψ hψ θ) τ β γ ∧
      IsScaled V A τ (d.i₀ * o.iA) (besselAuxiliaryVectors d (vecB o ζ)) γ β
        (normScale θ (fun i => τ (coef (ρ + 1) (-hQ L ζ ζ) i)) t₀) := by
  obtain ⟨β, hβ⟩ := (isHermitianAuxiliaryVectorSystem_besselVectors d o hζ).exists_isScaled τ γ fun i _ => normScale_ne_zero hθ
    (fun i => (map_ne_zero τ).2 (coef_ne_zero (p := ρ + 1) (neg_ne_zero.2 hζ.2) i)) h₀ i
  exact ⟨β, isBesFrame_of_scale hψ d o hζ rfl hβ fun i _ => normScale_succ hθ _ _ i, hβ⟩
end GlobalTheory.LocFrame
