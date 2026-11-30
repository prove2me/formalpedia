-- Prove2me | solution 1 for LevelTowerAlt.real_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:11:42.162337+00:00
-- url     : https://prove2.me/submissions/6cfd3489-f8fb-479a-bc3e-3fd52657665d

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_3c.hex_dd.Thm_LevelTowerAlt_basis_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {ι : Type} {v : ι → Λ} (h : LinearIndependent ℤ v) :
    LinearIndependent ℝ fun i => R.P (v i) := by
  haveI := R.free
  haveI := R.fin
  let e := Module.Free.chooseBasis ℤ Λ
  let bR := Algebra.TensorProduct.basis ℝ e
  let L : TensorProduct ℤ ℝ Λ →ₗ[ℝ] (Fin g → ℂ) := LinearMap.liftBaseChange ℝ R.P.toIntLinearMap
  have hL : ∀ (r : ℝ) (y : Λ), L (TensorProduct.tmul ℤ r y) = r • R.P y := fun r y => by
    simp [L, LinearMap.liftBaseChange_tmul]
  have hli := basis_indep R e
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    rw [← bR.sum_repr z] at hz
    rw [map_sum] at hz
    simp only [map_smul, bR, Algebra.TensorProduct.basis_apply, hL, one_smul] at hz
    have h0 := Fintype.linearIndependent_iff.mp hli _ hz
    rw [← bR.sum_repr z]
    simp [bR, h0]
  have h2 := (Module.Flat.linearIndependent_one_tmul (S := ℝ) h).map' L hker
  have h3 : (fun i => R.P (v i)) = (L ∘ fun x => TensorProduct.tmul ℤ (1 : ℝ) (v x)) := by
    funext i
    simp [hL]
  rw [h3]
  exact h2
end LevelTowerAlt
