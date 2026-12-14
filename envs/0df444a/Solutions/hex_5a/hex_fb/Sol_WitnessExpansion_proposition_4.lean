-- Prove2me | solution 1 for WitnessExpansion.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:51:21.605361+00:00
-- url     : https://prove2.me/submissions/bc706671-95dc-4b06-8d88-f097f7950289

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

open scoped MatrixOrder in
theorem trace_mul_nonneg_aux {D : Type} [Fintype D] [DecidableEq D] {A ρ : Matrix D D ℂ}
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (A * ρ).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have h1 : (A * (star B * B)).trace = (B * A * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem re_trace_le_specNorm {D : Type} [Fintype D] [DecidableEq D] {W ρ : Matrix D D ℂ}
    (hW : W.IsHermitian) (hρ : IsState ρ) :
    (W * ρ).trace.re ≤ specNorm W := by
  have hA : (((specNorm W : ℝ) : ℂ) • (1 : Matrix D D ℂ) - W).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have := hW.eq
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, this]
      simp
    · intro x
      set x' : EuclideanSpace ℂ D := WithLp.toLp 2 x with hx'
      have hq : star x ⬝ᵥ (W *ᵥ x) = inner ℂ x' (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x') := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [hx', dotProduct_comm]
      have hn : star x ⬝ᵥ x = ((‖x'‖ ^ 2 : ℝ) : ℂ) := by
        have := EuclideanSpace.inner_eq_star_dotProduct x' x'
        rw [inner_self_eq_norm_sq_to_K] at this
        simp [hx'] at this ⊢
        rw [this, dotProduct_comm]
      have hle : ‖inner ℂ x' (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x')‖ ≤ specNorm W * ‖x'‖ ^ 2 := by
        calc _ ≤ ‖x'‖ * ‖Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x'‖ := norm_inner_le_norm _ _
          _ ≤ ‖x'‖ * (specNorm W * ‖x'‖) := by
            gcongr; exact (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W).le_opNorm x'
          _ = _ := by ring
      have hT : IsSelfAdjoint (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) := by
        have : star W = W := hW.eq
        have h2 := map_star (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)) W
        rw [this] at h2
        exact h2.symm
      have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)
      have hc := hsym.conj_inner_sym x' x'
      have hq2 : (starRingEnd ℂ) (star x ⬝ᵥ (W *ᵥ x)) = star x ⬝ᵥ (W *ᵥ x) := by
        rw [hq, inner_conj_symm]
        exact (by simpa using hc : inner ℂ x' ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) x') = inner ℂ ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) x') x').symm
      have him := Complex.conj_eq_iff_im.mp hq2
      have hre : (star x ⬝ᵥ (W *ᵥ x)).re ≤ specNorm W * ‖x'‖ ^ 2 :=
        (Complex.re_le_norm _).trans (hq ▸ hle)
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hn]
      rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.nonneg_iff]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, him]
      constructor
      · linarith
      · simp
  have := trace_mul_nonneg_aux hA hρ.1
  have h2 : ((((specNorm W : ℝ) : ℂ) • (1 : Matrix D D ℂ) - W) * ρ).trace.re = specNorm W - (W*ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, hρ.2]
    simp
  linarith



theorem abs_re_trace_le {D : Type} [Fintype D] [DecidableEq D] {W ρ : Matrix D D ℂ}
    (hW : W.IsHermitian) (hρ : IsState ρ) :
    |(W * ρ).trace.re| ≤ specNorm W := by
  rw [abs_le]
  refine ⟨?_, re_trace_le_specNorm hW hρ⟩
  have h := re_trace_le_specNorm (W := -W) (by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_neg, hW.eq]) hρ
  have h2 : specNorm (-W) = specNorm W := by
    unfold specNorm; rw [map_neg, norm_neg]
  rw [h2, Matrix.neg_mul, Matrix.trace_neg] at h
  simp at h
  linarith

theorem specNorm_pos {D : Type} [Fintype D] [DecidableEq D] {W : Matrix D D ℂ} (hW : W ≠ 0) :
    0 < specNorm W := by
  unfold specNorm
  refine norm_pos_iff.mpr ?_
  intro h
  apply hW
  exact (map_eq_zero_iff _ (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)).injective).mp h

namespace WitnessEnsemble
variable {D : Type} [Fintype D] [DecidableEq D] {F : Set (Matrix D D ℂ)} (E : WitnessEnsemble D F)

theorem W_ne (m : E.Ω) : E.W m ≠ 0 := by
  obtain ⟨ρ, -, -, h⟩ := E.detects m
  intro h0
  rw [h0] at h
  simp at h

theorem fval_eq {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    E.fval ρ m = 1 - (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by
  unfold fval stdW standardize
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, hρ.2, Matrix.smul_mul, Matrix.trace_smul]
  simp

theorem fval_gt {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    1 < E.fval ρ m ↔ (E.W m * ρ).trace.re < 0 := by
  have hp := specNorm_pos (E.W_ne m)
  rw [E.fval_eq hρ]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : 0 ≤ (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by positivity
    linarith
  · intro h
    have : (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hp) h
    linarith

theorem fval_bounds {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    0 ≤ E.fval ρ m ∧ E.fval ρ m ≤ 2 := by
  have hp := specNorm_pos (E.W_ne m)
  have h := abs_re_trace_le (E.hermitian_W m) hρ
  rw [abs_le] at h
  rw [E.fval_eq hρ]
  have h1 : (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re ≤ 1 := by
    calc _ ≤ (specNorm (E.W m))⁻¹ * specNorm (E.W m) := by gcongr; exact h.2
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h2 : -1 ≤ (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by
    calc (-1:ℝ) = (specNorm (E.W m))⁻¹ * (-specNorm (E.W m)) := by field_simp
      _ ≤ _ := by gcongr; exact h.1
  constructor <;> linarith

theorem fval_free_le {σ : Matrix D D ℂ} (hσ : σ ∈ F) (hs : IsState σ) (m : E.Ω) :
    E.fval σ m ≤ 1 := by
  by_contra h
  push_neg at h
  have := (E.fval_gt hs m).mp h
  have := E.nonneg_free m σ hσ
  linarith

end WitnessEnsemble

theorem main {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessEnsemble D F) :
    E.essDetected ⊆ E.detectedInf ∧ (E.thresholdInf = 1 → E.essDetected = E.detectedInf) := by
  letI := E.mΩ
  haveI := E.isProb
  have hthr : E.thresholdInf ≤ 1 := by
    apply csSup_le (hFne.image _)
    rintro _ ⟨σ, hσ, rfl⟩
    have hs : IsState σ := hF hσ
    unfold WitnessEnsemble.linfNorm essSup
    apply limsup_le_of_le
    · exact IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of ⟨0, fun m => (E.fval_bounds hs m).1⟩)
    · exact Eventually.of_forall fun m => E.fval_free_le hσ hs m
  have h1 : ∀ ρ ∈ E.essDetected, 1 < E.linfNorm ρ := by
    rintro ρ ⟨hρ, hpos⟩
    have hS : {m | ρ ∈ E.singleDetected m} = ⋃ n : ℕ, {m | 1 + 1 / ((n:ℝ) + 1) ≤ E.fval ρ m} := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, WitnessEnsemble.singleDetected]
      constructor
      · rintro ⟨-, h⟩
        have h' := (E.fval_gt hρ m).mpr h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h')
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        refine ⟨hρ, (E.fval_gt hρ m).mp ?_⟩
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    rw [hS] at hpos
    obtain ⟨n, hn⟩ : ∃ n : ℕ, E.μ {m | 1 + 1 / ((n:ℝ) + 1) ≤ E.fval ρ m} ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hpos.ne' (measure_iUnion_null hc)
    have hf : ∃ᶠ m in ae E.μ, 1 + 1 / ((n:ℝ) + 1) ≤ E.fval ρ m := frequently_ae_iff.mpr hn
    have := le_limsup_of_frequently_le hf
      (isBoundedUnder_of ⟨2, fun m => (E.fval_bounds hρ m).2⟩ : IsBoundedUnder (· ≤ ·) (ae E.μ) (E.fval ρ))
    have hpos' : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    unfold WitnessEnsemble.linfNorm essSup
    linarith
  refine ⟨?_, fun h1' => ?_⟩
  · intro ρ hρ
    exact ⟨hρ.1, lt_of_le_of_lt hthr (h1 ρ hρ)⟩
  · apply Set.Subset.antisymm
    · intro ρ hρ
      exact ⟨hρ.1, lt_of_le_of_lt hthr (h1 ρ hρ)⟩
    · rintro ρ ⟨hρ, hlt⟩
      refine ⟨hρ, ?_⟩
      rw [h1'] at hlt
      by_contra hc
      have hz : E.μ {m | ρ ∈ E.singleDetected m} = 0 := by
        by_contra hz; exact hc (pos_iff_ne_zero.mpr hz)
      have hae : ∀ᵐ m ∂E.μ, E.fval ρ m ≤ 1 := by
        have : ∀ᵐ m ∂E.μ, m ∉ {m | ρ ∈ E.singleDetected m} := measure_eq_zero_iff_ae_notMem.mp hz
        filter_upwards [this] with m hm
        by_contra h
        push_neg at h
        exact hm ⟨hρ, (E.fval_gt hρ m).mp h⟩
      have : E.linfNorm ρ ≤ 1 := by
        unfold WitnessEnsemble.linfNorm essSup
        apply limsup_le_of_le
        · exact IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of ⟨0, fun m => (E.fval_bounds hρ m).1⟩)
        · exact hae
      linarith

end WitnessExpansion

theorem solution {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ WitnessExpansion.States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessExpansion.WitnessEnsemble D F) :
    E.essDetected ⊆ E.detectedInf ∧ (E.thresholdInf = 1 → E.essDetected = E.detectedInf) :=
  WitnessExpansion.main F hF hFne hFc E
