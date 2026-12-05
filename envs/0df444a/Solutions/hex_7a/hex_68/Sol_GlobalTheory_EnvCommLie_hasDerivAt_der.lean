-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.hasDerivAt_der
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:31:18.48566+00:00
-- url     : https://prove2.me/submissions/f63fbea6-5e37-45a9-bd4d-d604aff4172c

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_92.hex_b4.Thm_GlobalTheory_SmoothForms_DerLinear_contDiff_exp
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_SmoothForms_DerLinear_exp_unitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}
theorem solution (H : IsLieData σ j s) (Y : L) {Ψ Ψ' : ℝ → G → ℂ} (hΨ : JointSm σ s Ψ)
    (hd : ∀ t x, HasDerivAt (fun t => Ψ t x) (Ψ' t x) t) (t : ℝ) (x : G) :
    HasDerivAt (fun t => Der (expMap j s) Y (Ψ t) x) (Der (expMap j s) Y (Ψ' t) x) t := by
  have hc : ContDiff ℝ ∞ fun r : ℝ => NormedSpace.exp (j (r • Y)) :=
    (DerLinear.contDiff_exp H).comp (contDiff_id.smul contDiff_const)
  set F : ℝ × ℝ → ℂ := fun q => Ψ q.1 (x * s (NormedSpace.exp (j (q.2 • Y)))) with hFdef
  have hF : ContDiff ℝ ∞ F := hΨ x ℝ _ hc (fun r => DerLinear.exp_unitary H _)
  have hdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e1 : ∀ t', Der (expMap j s) Y (Ψ t') x = fderiv ℝ F (t', 0) ((0 : ℝ), (1 : ℝ)) := fun t' =>
    ((hdiff _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t').prodMk (hasDerivAt_id' (0 : ℝ)))).deriv
  have e2 : ∀ t' r, Ψ' t' (x * expMap j s (r • Y)) = fderiv ℝ F (t', r) ((1 : ℝ), (0 : ℝ)) := fun t' r =>
    (hd t' _).unique ((hdiff _).hasFDerivAt.comp_hasDerivAt t' ((hasDerivAt_id' t').prodMk (hasDerivAt_const t' r)))
  have e3 : Der (expMap j s) Y (Ψ' t) x = fderiv ℝ (fderiv ℝ F) (t, 0) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    have : (fun r => Ψ' t (x * expMap j s (r • Y))) = fun r => fderiv ℝ F (t, r) ((1 : ℝ), (0 : ℝ)) := funext (e2 t)
    change deriv (fun r => Ψ' t (x * expMap j s (r • Y))) 0 = _
    rw [this]
    have h := (hdd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ)))
    have h2 := h.clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : ℝ)))
    simpa using h2.deriv
  have hL : HasDerivAt (fun t' => fderiv ℝ F (t', 0) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ F) (t, 0) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) t := by
    have h := (hdd _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
    simpa using h.clm_apply (hasDerivAt_const t ((0 : ℝ), (1 : ℝ)))
  have hsym := (hF.contDiffAt (x := (t, (0 : ℝ)))).isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  rw [e3, ← hsym ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))]
  exact hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' => e1 t')
