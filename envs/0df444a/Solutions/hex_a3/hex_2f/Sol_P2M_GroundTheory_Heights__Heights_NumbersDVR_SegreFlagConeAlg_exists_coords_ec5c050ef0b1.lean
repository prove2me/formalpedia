-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagConeAlg_exists_coords_ec5c050ef0b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:33:35.671416+00:00
-- url     : https://prove2.me/submissions/bde6a7e2-1983-4f78-858f-3c2fbb588959

import Mathlib
import Definitions.hex_5d.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagConeAlg
import Definitions.hex_40.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairConeAlg
import Definitions.hex_04.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureModel
import Definitions.hex_8e.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagConeAlg
import Theorems.hex_54.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagConeAlg_sum_castLE_755031291b04
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagConeAlg_apply_castLE_b8045d7b44e9
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagConeAlg
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagConeAlg
theorem _root_.solution {Ω : Type*} [Field Ω] {E : Type*} [AddCommGroup E] [Module Ω E] {Φ : Type*} [Field Φ]
    [Algebra Ω Φ] {N k : ℕ} (hkN : k ≤ N) (w : Module.Basis (Fin N) Ω E) (u : Fin k → E)
    (hu : ∀ q (j : Fin N), k ≤ (j : ℕ) → w.repr (u q) j = 0)
    (hdet : (Matrix.of fun q j : Fin k => w.repr (u q) (Fin.castLE hkN j)).det ≠ 0)
    (s : Fin N → Φ) (hs : ∀ j : Fin N, k ≤ (j : ℕ) → s j = 0) :
    ∃ s' : Fin k → Φ, ∀ ψ : Module.Dual Ω E,
      ∑ j, s j * algebraMap Ω Φ (ψ (w j)) = ∑ q, s' q * algebraMap Ω Φ (ψ (u q)) := by
  classical
  set T : Matrix (Fin k) (Fin k) Ω := Matrix.of fun q j : Fin k => w.repr (u q) (Fin.castLE hkN j) with hT
  let TΦ : Matrix (Fin k) (Fin k) Φ := (algebraMap Ω Φ).mapMatrix T
  have hTΦ : IsUnit TΦ.det := by
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero _).2 hdet)
  let sk : Fin k → Φ := fun j => s (Fin.castLE hkN j)
  refine ⟨Matrix.vecMul sk TΦ⁻¹, fun ψ => ?_⟩
  have hsk : Matrix.vecMul (Matrix.vecMul sk TΦ⁻¹) TΦ = sk := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hTΦ, Matrix.vecMul_one]
  rw [sum_castLE hkN _ fun j hj => by rw [hs j hj, zero_mul]]
  simp_rw [apply_castLE hkN w (u _) (hu _) ψ, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun hsk j
  simp only [Matrix.vecMul, dotProduct] at h
  show sk j * _ = _
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [TΦ, RingHom.mapMatrix_apply, Matrix.map_apply, hT, Matrix.of_apply, map_mul, Matrix.vecMul, dotProduct]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagConeAlg
