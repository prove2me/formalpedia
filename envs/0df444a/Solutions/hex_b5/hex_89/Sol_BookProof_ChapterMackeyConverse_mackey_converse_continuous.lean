-- Prove2me | solution 1 for BookProof.ChapterMackeyConverse.mackey_converse_continuous
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T01:11:26.8194+00:00
-- url     : https://prove2.me/submissions/3395b301-b466-49a7-8a60-a107ef67fdb4

-- Generated from ChapterMackeyConverse.lean — solution of BookProof.ChapterMackeyConverse.mackey_converse_continuous
import Mathlib
import Definitions.hex_83.hex_d8.Def_ChapterMackeyConverse
import Definitions.hex_3b.hex_43.Def_ChapterPvmMeasure
import Definitions.hex_a4.hex_4c.Def_ChapterPvmCyclicUnitary
import Definitions.hex_28.hex_18.Def_ChapterMackeyCocycle
import Definitions.hex_0b.hex_35.Def_ChapterElectroweakFieldStrength
import Definitions.hex_64.hex_10.Def_ChapterMackeyQuasiInvariant
open BookProof.ChapterMackeyConverse



open MeasureTheory
open scoped InnerProductSpace


open BookProof.ChapterPvmMeasure BookProof.ChapterMackeyQuasiInvariant
open BookProof.ChapterPvmCyclicUnitary BookProof.ChapterMackeyCocycle
open BookProof.ChapterElectroweakFieldStrength
open BookProof.ChapterMackeyQuasiInvariant

variable {G X H : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {G X H : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
theorem solution (S : ContinuousImprimitivitySystem G X H) (ψ : H)
    (hcyc : IsCyclic S.P ψ) :
    ∃ (W : Lp ℂ 2 (pvmMeasure S.P ψ) ≃ₗᵢ[ℂ] H) (u : G → X → ℂ),
      QuasiInvariant (pvmMeasure S.P ψ) G ∧
      (∀ g x, ‖u g x‖ = 1) ∧ (∀ g, Measurable (u g)) ∧
      (∀ (E : Set X) (hE : MeasurableSet E) (f : Lp ℂ 2 (pvmMeasure S.P ψ)),
          W (proj (pvmMeasure S.P ψ) hE f) = S.P.p E (W f)) ∧
      (∀ (g : G) (f : Lp ℂ 2 (pvmMeasure S.P ψ)),
          ((W.symm (S.U g (W f))) : X → ℂ) =ᵐ[pvmMeasure S.P ψ]
            fun x => u g x * (sqrtDens (pvmMeasure S.P ψ) g x : ℂ) * (f : X → ℂ) (g⁻¹ • x)) := by

  set μ := pvmMeasure S.P ψ with hμ
  set W := swEquiv S.P ψ hcyc with hW
  -- the unitary `W` carries multiplication by indicators to the projection-valued measure
  have hWproj : ∀ (E : Set X) (hE : MeasurableSet E) (f : Lp ℂ 2 μ),
      W (proj μ hE f) = S.P.p E (W f) := fun _ hE f => swCLM_proj S.P ψ hE f
  -- transport the representation to `L²(X, μ)`
  set V : G → (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) := fun g => W.trans ((S.U g).trans W.symm) with hV
  have key : ∀ (g : G) (v : Lp ℂ 2 μ), W (V g v) = S.U g (W v) := by
    intro g v
    exact W.apply_symm_apply _
  have hcov : Covariant μ S.measurable V := by
    intro g E hE f
    refine W.injective ?_
    rw [key, hWproj, S.covariant g hE, hWproj, key]
  obtain ⟨hqi, u, hu1, humeas, hform⟩ := covariant_unitary_is_induced hcov
  refine ⟨W, u, hqi, hu1, humeas, hWproj, fun g f => ?_⟩
  exact hform g f
