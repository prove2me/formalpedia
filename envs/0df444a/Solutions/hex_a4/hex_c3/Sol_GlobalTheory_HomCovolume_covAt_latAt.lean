-- Prove2me | solution 1 for GlobalTheory.HomCovolume.covAt_latAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:53:27.991145+00:00
-- url     : https://prove2.me/submissions/7efeb3a1-3c3c-4d29-9288-ab5910981a9c

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_HomCovolume_HasCov_of_det
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_HomCovolume_det_real_mulVec
import Theorems.hex_cb.hex_99.Thm_GlobalTheory_HomCovolume_hasCov_vec
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_HomCovolume_mem_latAt
import Theorems.hex_74.hex_62.Thm_GlobalTheory_HomCovolume_det_ne_zero_of_detNorm
import Theorems.hex_a6.hex_22.Thm_GlobalTheory_HomCovolume_det_map_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HomCovolume
theorem _root_.solution (hE : IsTotallyComplex E) {j : ℕ} (Λ : Submodule (𝓞 E) (Fin j → E))
    (P : Matrix (Fin j) (Fin j) E) (c : Fin j → FractionalIdeal (𝓞 E)⁰ E) (hP : P.det ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hΛ : ∀ y, y ∈ Λ ↔ ∀ i, (P *ᵥ y) i ∈ c i) (g : MatInf E j)
    (hg : 0 < detNorm E j g) :
    covAt E j (latAt E j Λ g) =
      (∏ i, (FractionalIdeal.absNorm (c i) : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E) /
        ∏ w : InfinitePlace E, ‖(P.map w.embedding * Matrix.of (g w)).det‖ ^ 2 := by
  classical
  obtain ⟨L₀, hL₀, hcov⟩ := hasCov_vec E hE c hc
  have hMdet : ∀ w : InfinitePlace E, (P.map w.embedding * Matrix.of (g w)).det ≠ 0 := fun w => by
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_map_ne_zero E hP w) (det_ne_zero_of_detNorm E hg w)
  let φ : VecInf E j →ₗ[ℝ] VecInf E j := LinearMap.pi fun w =>
    ((Matrix.toLin' (P.map w.embedding * Matrix.of (g w))).restrictScalars ℝ) ∘ₗ LinearMap.proj w
  have hφ : ∀ z w, φ z w = (P.map w.embedding * Matrix.of (g w)) *ᵥ z w := fun z w => rfl
  have hdet : LinearMap.det φ = ∏ w, ‖(P.map w.embedding * Matrix.of (g w)).det‖ ^ 2 := by
    rw [LinearMap.det_pi]
    exact Finset.prod_congr rfl fun w _ => det_real_mulVec _
  have hpos : 0 < ∏ w, ‖(P.map w.embedding * Matrix.of (g w)).det‖ ^ 2 :=
    Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 (hMdet w)) 2
  have hmem : ∀ z, z ∈ latAt E j Λ g ↔ φ z ∈ L₀ := by
    intro z
    rw [mem_latAt, hL₀]
    constructor
    · rintro ⟨y, hy, hz⟩ i
      refine ⟨(P *ᵥ y) i, (hΛ y).1 hy i, fun w => ?_⟩
      rw [hφ, hz w, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_detNorm E hg w)), Matrix.mul_one,
        RingHom.map_mulVec]
      rfl
    · intro h
      choose x hx hxw using h
      refine ⟨P⁻¹ *ᵥ x, (hΛ _).2 fun i => ?_, fun w => ?_⟩
      · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP), Matrix.one_mulVec]
        exact hx i
      · have hx' : (fun a => w.embedding (x a)) = (P.map w.embedding * Matrix.of (g w)) *ᵥ z w := by
          funext i
          rw [← hφ]
          exact (hxw i w).symm
        have hinv : P⁻¹.map w.embedding * P.map w.embedding = 1 := by
          rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP)]
          exact Matrix.map_one _ (map_zero _) (map_one _)
        have hy : (fun a => w.embedding ((P⁻¹ *ᵥ x) a)) = P⁻¹.map w.embedding *ᵥ fun a => w.embedding (x a) := by
          funext a
          exact RingHom.map_mulVec _ _ _ _
        rw [hy, hx', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Matrix.of (g w))⁻¹, ← Matrix.mul_assoc (P⁻¹.map _), hinv, Matrix.one_mul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_detNorm E hg w)), Matrix.one_mulVec]
  obtain ⟨_, _, h⟩ := HasCov.of_det φ (hdet ▸ hpos.ne') hmem hcov
  rw [covAt, h, hdet, abs_of_pos hpos]
end GlobalTheory.HomCovolume
