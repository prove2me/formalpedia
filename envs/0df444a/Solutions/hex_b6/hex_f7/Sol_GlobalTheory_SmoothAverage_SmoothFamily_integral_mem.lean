-- Prove2me | solution 1 for GlobalTheory.SmoothAverage.SmoothFamily.integral_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:08.562922+00:00
-- url     : https://prove2.me/submissions/3c0087a5-27c0-454a-9256-e30c7a827600

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_50.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorWordActionContinuous
import Definitions.hex_e8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinear
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormSumLieWordInner
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Theorems.hex_0c.hex_8e.Thm_GlobalTheory_SmVec_gram_unit
import Theorems.hex_ea.hex_a5.Thm_GlobalTheory_SmVec_isURepOn_trRep
import Theorems.hex_1a.hex_2d.Thm_GlobalTheory_SmVec_word_append
import Theorems.hex_90.hex_18.Thm_GlobalTheory_SmVec_word_mem
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_SmVecLinear_dRep_linear
import Theorems.hex_28.hex_cd.Thm_GlobalTheory_SmoothAverage_SmoothFamily_hasDerivAt
import Theorems.hex_07.hex_d5.Thm_GlobalTheory_SmoothAverage_integrable_of_continuous
import Theorems.hex_f5.hex_19.Thm_GlobalTheory_SmoothAverage_mem_smSub_of_closed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix GlobalTheory.SmVec GlobalTheory.SmVec.WordCont MeasureTheory Filter Asymptotics
open GlobalTheory.UnitarySmVec (pr pr_zero pr_succ pr_conj)
open scoped ContDiff InnerProductSpace Topology
namespace GlobalTheory.SmoothAverage
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
section Integral
variable [CompleteSpace H] {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasureOnCompacts μ]
omit [CompleteSpace H] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
end Integral
end GlobalTheory.SmoothAverage
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix GlobalTheory.SmVec GlobalTheory.SmVec.WordCont MeasureTheory Filter Asymptotics
open GlobalTheory.UnitarySmVec (pr pr_zero pr_succ pr_conj)
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmoothAverage
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable [CompleteSpace H] {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasureOnCompacts μ]
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {P : Matrix (Fin n) (Fin n) ℂ}
theorem solution (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm ε * P = G) (hσ : IsURepOn (UJset ε) σ)
    {F : K → H} (hF : SmoothFamily G (trRep σ P) F) : ∫ k, F k ∂μ ∈ smSub G (trRep σ P) := by
  have hG := gram_unit hP h
  have hπ := isURepOn_trRep hP h hσ
  refine mem_smSub_of_closed hG hπ {v | ∃ F : K → H, SmoothFamily G (trRep σ P) F ∧ ∫ k, F k ∂μ = v} ?_ _
    ⟨F, hF, rfl⟩
  rintro _ ⟨F, hF, rfl⟩
  have hw : ∀ X : lieSub G, SmoothFamily G (trRep σ P) fun k => dRep (trRep σ P) X (F k) := fun X =>
    hF.word hG hπ (l := [X.1]) fun Y hY => by rw [List.mem_singleton.1 hY]; exact X.2
  have hi : ∀ X : lieSub G, Integrable (fun k => dRep (trRep σ P) X (F k)) μ := fun X =>
    integrable_of_continuous μ ((hw X).2 [] (by simp))
  have hlin := fun k => GlobalTheory.SmVecLinear.dRep_linear n ε H σ P G hP h hσ _ (hF.1 k)
  refine ⟨{ toFun := fun X => ∫ k, dRep (trRep σ P) X (F k) ∂μ
            map_add' := fun X Y => ?_
            map_smul' := fun a X => ?_ }, fun X => ⟨⟨_, hw X, rfl⟩, hF.hasDerivAt μ hG hπ X.2⟩⟩
  · rw [← integral_add (hi X) (hi Y)]
    simp only [Submodule.coe_add, fun k => (hlin k).1 _ X.2 _ Y.2]
  · rw [RingHom.id_apply, ← integral_smul]
    simp only [Submodule.coe_smul, fun k => (hlin k).2 a _ X.2, Complex.coe_smul]
