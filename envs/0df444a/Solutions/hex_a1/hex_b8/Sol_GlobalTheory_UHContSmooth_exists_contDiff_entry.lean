-- Prove2me | solution 1 for GlobalTheory.UHContSmooth.exists_contDiff_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:05:29.3205+00:00
-- url     : https://prove2.me/submissions/43245c08-e856-416c-965f-ffc083a97017

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_UHContSmooth_exists_contDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.UHContSmooth
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.UHContSmooth
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix (Fin n) (Fin n) ℂ}
    {ρ : Matrix (Fin n) (Fin n) ℂ → Matrix ι ι ℂ} (hH : H * H = 1) (h1 : ρ 1 = 1)
    (hmul : ∀ g ∈ PI.UpqRep.UH H, ∀ h ∈ PI.UpqRep.UH H, ρ (g * h) = ρ g * ρ h)
    (hcont : ∀ i j, ContinuousOn (fun g => ρ g i j) (PI.UpqRep.UH H)) (i j : ι)
    (x₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (U : Set (Matrix (Fin n) (Fin n) ℂ)) (F : (Fin n → Fin n → ℂ) → ℂ), IsOpen U ∧ x₀ ∈ U ∧
      ContDiff ℝ ∞ F ∧ ∀ x ∈ U, x ∈ PI.UpqRep.UH H → ρ x i j = F (Matrix.of.symm x) := by
  obtain ⟨F, hF, hFe⟩ := exists_contDiff hH h1 hmul
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hcont i j) x₀
  let A : (Fin n → Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun p => Matrix.of p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun m => m i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨Metric.ball x₀ 1, fun p => B (F (A p)), Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    (LinearMap.toContinuousLinearMap B).contDiff.comp
      (hF.comp (LinearMap.toContinuousLinearMap A).contDiff), fun x hx hxG => ?_⟩
  rw [hFe x hx hxG]
  rfl
end GlobalTheory.UHContSmooth
