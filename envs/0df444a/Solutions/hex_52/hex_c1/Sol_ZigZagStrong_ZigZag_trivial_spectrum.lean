-- Prove2me | solution 1 for ZigZagStrong.ZigZag.trivial_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:17:05.433542+00:00
-- url     : https://prove2.me/submissions/8e9b7225-eb12-4d94-86aa-619143198e3b

import Definitions.hex_51.hex_bc.Def_StrongConv
import Definitions.hex_00.hex_c5.Def_ZigZagStrong_ZigZag_Covers

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem tensorOp_apply_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin n => H)) (a : Fin m) :
    (tensorOp A T x) a = ∑ b, A a b • T (x b) := by
  simp [tensorOp, Pi.single_apply]

end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section
namespace ZigZagStrong.Dev.PT
open StrongConv Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end ZigZagStrong.Dev.PT
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.TS
open StrongConv ZigZagStrong.ZigZag

/-- constant cloud with value `s * w i` at cloud `i`. -/
def cst {d : ℕ} (n : ℕ) (w : Fin d → ℂ) : Clouds d (EuclideanSpace ℂ (Fin n)) :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun _ : Fin n => ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * w i))

theorem constEmb_apply {d : ℕ} (n : ℕ) (v : EuclideanSpace ℂ (Fin d)) :
    constantEmbedding d n v = cst n (fun i => v i) := by
  ext i j
  simp [constantEmbedding, amplify, cst, onesVec, mul_comm]

theorem perm_fix_const {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : ℂ) :
    permOp σ (WithLp.toLp 2 (fun _ : Fin n => z)) = WithLp.toLp 2 (fun _ : Fin n => z) := by
  ext j
  simp [permOp, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem tensor_cst {d c n : ℕ} (H : Gadget d c) (w : Fin d → ℂ) :
    StrongConv.tensorOp H.mat (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) (cst n w)
      = cst n (H.mat.mulVec w) := by
  ext a j
  have := ZigZagStrong.Dev.PT.tensorOp_apply_apply H.mat (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) (cst n w) a
  simp only [ContinuousLinearMap.coe_id', id_eq] at this
  rw [this]
  simp [cst, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem rotation_cst {d n : ℕ} (bar : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n)) (w : Fin d → ℂ) :
    rotation bar (fun i => StrongConv.permOp (σ i)) (cst n w) = cst n (fun i => w (bar.symm i)) := by
  ext i j
  simp [ZigZagStrong.ZigZag.rotation, cst, perm_fix_const]

theorem inner_cst {d : ℕ} (n : ℕ) (hn : 0 < n) (v w : Fin d → ℂ) :
    inner ℂ (cst n v) (cst n w) = ∑ i, (starRingEnd ℂ) (v i) * w i := by
  have hs : ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (n : ℂ) = 1 := by
    have h0 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have h1 : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have h2 : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
    rw [← h2]; field_simp
  simp only [cst, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.sum_const, mul_comm, mul_left_comm, mul_assoc]
  left
  linear_combination (starRingEnd ℂ) (v i) * hs

theorem adjoint_const_comp {d : ℕ} (n : ℕ) (hn : 0 < n) (y : EuclideanSpace ℂ (Fin d)) :
    ContinuousLinearMap.adjoint (constantEmbedding d n) (constantEmbedding d n y) = y := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, constEmb_apply, constEmb_apply, inner_cst n hn]
  simp [PiLp.inner_apply, mul_comm]

theorem elementary_sum_mulVec {d : ℕ} (f : Equiv.Perm (Fin d)) (hf : Function.Involutive f)
    (u : Fin d → ℂ) :
    (∑ i, elementary i (f i)).mulVec u = fun a => u (f a) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, elementary, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ y, (∑ x, (if a = f y ∧ x = y then (1 : ℂ) else 0) * u x) = if a = f y then u y else 0 := by
    intro y
    by_cases hy : a = f y
    · simp [hy]
    · simp [hy]
  simp only [h]
  rw [Finset.sum_eq_single (f a)]
  · simp [hf a]
  · intro y _ hy
    have : a ≠ f y := fun h' => hy (by rw [h', hf y])
    simp [this]
  · simp

end ZigZagStrong.Dev.TS
end
end

section
set_option autoImplicit false
noncomputable section

namespace ZigZagStrong.Dev.TS
open StrongConv ZigZagStrong.ZigZag

theorem trivialAdj_eq {d c n : ℕ} (hn : 0 < n)
    (H : Gadget d c) (bar : Equiv.Perm (Fin d)) (hb : Function.Involutive bar)
    (σ : Fin d → Equiv.Perm (Fin n)) :
    trivialAdj H bar σ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (H.mat * (∑ i, elementary i (bar i)) * H.mat) := by
  ext1 v
  have h1 : zigzag H bar (fun i => StrongConv.permOp (σ i)) (constantEmbedding d n v) =
      constantEmbedding d n (Matrix.toEuclideanCLM (𝕜 := ℂ) (H.mat * (∑ i, elementary i (bar i)) * H.mat) v) := by
    rw [constEmb_apply, constEmb_apply]
    unfold zigzag
    simp only [ContinuousLinearMap.comp_apply]
    rw [tensor_cst, rotation_cst, tensor_cst]
    congr 1
    ext a
    simp only [Matrix.ofLp_toEuclideanCLM]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, elementary_sum_mulVec bar hb]
    have hs : ∀ a, bar.symm a = bar a := fun a => bar.injective (by rw [Equiv.apply_symm_apply, hb a])
    simp [hs]
  show ContinuousLinearMap.adjoint (constantEmbedding d n)
      (zigzag H bar (fun i => StrongConv.permOp (σ i)) (constantEmbedding d n v)) = _
  rw [h1, adjoint_const_comp n hn]
end ZigZagStrong.Dev.TS

namespace ZigZagStrong.ZigZag
open Filter MeasureTheory
open scoped BigOperators Topology

theorem chk_trivial_spectrum {Γ : Type*} [Group Γ] {d c n : ℕ} (S : Generators Γ d)
  (H : Gadget d c) (hn : 0 < n) (π : Γ →* Equiv.Perm (Fin n)) :
  trivialAdj H S.flip (fun i => π (S.gen i)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (H.mat * (∑ i, elementary i (S.flip i)) * H.mat) ∧
  spectrum ℂ (trivialAdj H S.flip (fun i => π (S.gen i))) =
    spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (H.mat * (∑ i, elementary i (S.flip i)) * H.mat)) := by
  have h := ZigZagStrong.Dev.TS.trivialAdj_eq hn H S.flip S.flip_sq (fun i => π (S.gen i))
  exact ⟨h, by rw [h]⟩

end ZigZagStrong.ZigZag
end
end

theorem solution : type_of% @ZigZagStrong.ZigZag.chk_trivial_spectrum := @ZigZagStrong.ZigZag.chk_trivial_spectrum
