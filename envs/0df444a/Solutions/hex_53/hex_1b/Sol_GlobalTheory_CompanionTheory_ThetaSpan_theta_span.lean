-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.theta_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:26.211749+00:00
-- url     : https://prove2.me/submissions/821b08c3-42e2-4360-b06d-a7c04cc576f5

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_CompanionTheory_ThetaSpan_dense_torsion
import Theorems.hex_52.hex_7a.Thm_GlobalTheory_CompanionTheory_ThetaSpan_span_of_reps
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_CompanionTheory_ThetaSpan_continuous_nrm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution : ∀ {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ} (a : ArchFrame P z g), (∀ l l' : a.u.Λ, ∃ k : ℤ, (a.herm l l').im = k) → (∀ w : Fin g → ℂ, (∀ l : a.u.Λ, ∃ k : ℤ, (a.herm w l).im = k) → w ∈ a.u.Λ) → (∀ l l' : a.u.Λ, a.χ (l + l') = a.χ l * a.χ l' * Complex.exp (Real.pi * Complex.I * (a.herm l l').im)) → ∀ (m : ℕ) (θ : (Fin g → ℂ) → ℂ) (Ix : Type) [Fintype Ix] (r : Ix → Fin g → ℂ) (f : Ix → (Fin g → ℂ) → ℂ), 1 ≤ m → a.IsTheta 1 θ → θ ≠ 0 → (∀ w : Fin g → ℂ, (m : ℂ) • w ∈ a.u.Λ → ∃ i, w - r i ∈ a.u.Λ) → (∀ i, (m : ℂ) • r i ∈ a.u.Λ) → (∀ i, a.IsTheta (m ^ 2) (f i)) → (∀ i (w : Fin g → ℂ) (N : ℕ), 1 ≤ N → (N : ℂ) • w ∈ a.u.Λ → a.nrm (m ^ 2) (f i) w = a.nrm 1 θ (r i + (m : ℂ) • w)) → (∀ i w, a.nrm (m ^ 2) (f i) w = a.nrm 1 θ (r i + (m : ℂ) • w)) ∧ ∀ F, a.IsTheta (m ^ 2) F → ∃ c : Ix → ℂ, F = ∑ i, c i • f i := by
  intro S G _ _ P z g a hint huni _ m θ Ix _ r f hm hθ hθ0 hrep _ hf hnorm
  obtain ⟨hH, hpos, hχ, -⟩ := a.ah
  haveI := a.u.discrete
  have hs := a.u.full
  have hall : ∀ i w, a.nrm (m ^ 2) (f i) w = a.nrm 1 θ (r i + (m : ℂ) • w) := by
    intro i
    have hl : Continuous fun w : Fin g → ℂ => r i + (m : ℂ) • w := by fun_prop
    have := Continuous.ext_on (dense_torsion a.u.Λ hs)
      (continuous_nrm a (m ^ 2) (hf i).1.continuous)
      ((continuous_nrm a 1 hθ.1.continuous).comp hl)
      (fun w hw => by
        obtain ⟨N, hN, hw⟩ := hw
        exact hnorm i w N hN hw)
    exact congrFun this
  refine ⟨hall, fun F hF => ?_⟩
  exact span_of_reps a.u.Λ hs hH hpos a.χ hχ hint huni m hm θ hθ.1
    (fun l w => by
      have := hθ.2 l w
      rwa [pow_one] at this)
    hθ0 r f hrep (fun i => (hf i).1) (fun i w => hall i w) (fun i => (hf i).2) F hF.1 hF.2
end GlobalTheory.CompanionTheory.ThetaSpan
