-- Prove2me | solution 1 for GlobalTheory.FactorThetaChar.core_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:31:41.261542+00:00
-- url     : https://prove2.me/submissions/73fb7f7f-8687-4e32-86e1-219c60ec8c65

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_66.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvexStatement
import Definitions.hex_d6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleCoboundaryStatement
import Definitions.hex_34.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorHolomorphicSolutionStatement
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivialStatement
import Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivialStatement
import Definitions.hex_8a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystem
import Theorems.hex_04.hex_f4.Thm_GlobalTheory_FactorThetaChar_transl_transl
import Theorems.hex_0f.hex_04.Thm_GlobalTheory_FactorThetaChar_differentiableOn_transl
import Theorems.hex_d3.hex_dc.Thm_GlobalTheory_ThetaDefect_transl_transl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorThetaChar
namespace GlobalTheory.FactorThetaChar
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (QCOB : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ H : Fl g → Pt E g → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (H l) (cov U g)) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, H (l + l') P = H l (transl τ l' P) + H l' P) → ∀ b ∈ U, ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ∃ K : Pt E g → ℂ, DifferentiableOn ℂ K (cov V g) ∧ ∀ i : Fin g, ∀ P ∈ cov V g, H (Pi.single (Sum.inr i) (1 : ℝ)) P = K (transl τ (Pi.single (Sum.inr i) (1 : ℝ)) P) - K P) (PCORE : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ H : Fl g → Pt E g → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (H l) (cov U g)) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, H (l + l') P = H l (transl τ l' P) + H l' P) → (∀ i : Fin g, ∀ P ∈ cov U g, H (Pi.single (Sum.inr i) (1 : ℝ)) P = 0) → ∀ b ∈ U, ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ∃ K : Pt E g → ℂ, DifferentiableOn ℂ K (cov V g) ∧ ∃ μ : Fl g → E → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (μ l) V) ∧ (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b' ∈ V, μ (l + l') b' = μ l b' + μ l' b') ∧ ∀ l ∈ stdLat g, ∀ P ∈ cov V g, H l P = K (transl τ l P) - K P + μ l P.1) : ∀ {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ H : Fl g → Pt E g → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (H l) (cov U g)) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, H (l + l') P = H l (transl τ l' P) + H l' P) → ∀ b ∈ U, ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧ ∃ K : Pt E g → ℂ, DifferentiableOn ℂ K (cov V g) ∧ ∃ μ : Fl g → E → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (μ l) V) ∧ (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b' ∈ V, μ (l + l') b' = μ l b' + μ l' b') ∧ ∀ l ∈ stdLat g, ∀ P ∈ cov V g, H l P = K (transl τ l P) - K P + μ l P.1 := by
  intro U τ hτ H hHd hHc b hb
  obtain ⟨V1, hV1o, hbV1, hV1U, K1, hK1d, hK1⟩ := QCOB hτ H hHd hHc b hb
  have hτ1 : IsPeriodMap V1 τ :=
    ⟨hV1o, fun i k => (hτ.2.1 i k).mono hV1U, fun b' hb' => hτ.2.2 b' (hV1U hb')⟩
  have hcov1 : cov V1 g ⊆ cov U g := fun P hP => ⟨hV1U hP.1, trivial⟩
  have hmaps : ∀ l : Fl g, Set.MapsTo (transl τ l) (cov V1 g) (cov V1 g) :=
    fun l P hP => ⟨hP.1, trivial⟩
  obtain ⟨V, hVo, hbV, hVV1, K2, hK2d, μ, hμd, hμa, hK2⟩ := PCORE hτ1
    (fun l P => H l P - (K1 (transl τ l P) - K1 P))
    (fun l hl => ((hHd l hl).mono hcov1).sub
      ((hK1d.comp (differentiableOn_transl hτ1 l) (hmaps l)).sub hK1d))
    (fun l hl l' hl' P hP => by
      have h1 := hHc l hl l' hl' P (hcov1 hP)
      rw [h1, transl_transl]
      ring)
    (fun i P hP => by
      rw [hK1 i P hP]
      ring) b hbV1
  refine ⟨V, hVo, hbV, hVV1.trans hV1U, fun P => K1 P + K2 P, hK1d.mono
    (fun P hP => ⟨hVV1 hP.1, trivial⟩) |>.add hK2d, μ, hμd, hμa, fun l hl P hP => ?_⟩
  have := hK2 l hl P hP
  dsimp only at this ⊢
  linear_combination this
end GlobalTheory.FactorThetaChar
