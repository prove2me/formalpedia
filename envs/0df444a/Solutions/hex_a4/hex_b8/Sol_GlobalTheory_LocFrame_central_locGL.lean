-- Prove2me | solution 1 for GlobalTheory.LocFrame.central_locGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:09:27.413379+00:00
-- url     : https://prove2.me/submissions/b70c02e7-c621-479b-bca7-fed1cd211e5b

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
import Theorems.hex_de.hex_17.Thm_GlobalTheory_LocFrame_isSys_fj
import Theorems.hex_9d.hex_c3.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_simple_mem
import Theorems.hex_24.hex_38.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_piW_simple
import Theorems.hex_72.hex_51.Thm_GlobalTheory_LocFrame_IsHermitianAuxiliaryVectorSystem_piW_cA_simple
import Theorems.hex_fd.hex_02.Thm_GlobalTheory_LocFrame_trHalf_of_mem
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
theorem _root_.solution {σ : ℕ} (d : HypDec V V₀ (σ + 1)) {γ : LatFrame (Fv D.host.F v) n (Fin V₀.rank)}
    {β : LatFrame (Fv D.host.F v) (n ⊕ Fin (2 * (σ + 1))) (Fin V.rank)} (hβ : IsScaled V V₀ τ d.i₀ (fourierJacobiVectors d) γ β t) {p : ℕ}
    {g : GL (n ⊕ Fin (2 * (σ + 1))) (Fv D.host.F v)} (hg : g ∈ N _ n _ p) {b : D.host.E} (hb : star b = b) :
    trHalf D (incA D b * hA V (locGL V τ β g) (colN d.e' σ) (colN d.e' σ)) =
      atPlace v (τ (D.host.xi0 * b) * (t σ / t (σ + 1) * ent g σ)) := by
  have e : fourierJacobiVectors d (σ + 1) = colN d.e' σ := by
    rw [fourierJacobiVectors, if_neg (by omega)]; congr 1; omega
  have h0 := (isSys_fj d).simple_mem (τ := τ) (β := β) g (i := σ) (by omega)
  have h1 := (isSys_fj d).piW_simple hβ g (i := σ) (by omega)
  have h2 := (isSys_fj d).piW_cA_simple hβ hg (i := σ) (by omega)
  rw [show 2 * (σ + 1) - 1 - σ = σ + 1 by omega, e] at h0 h1 h2
  rw [show 2 * (σ + 1) - 2 - σ = σ by omega] at h2
  rw [map_one, one_mul] at h1 h2
  exact trHalf_of_mem hb h0 h1 h2
end GlobalTheory.LocFrame
