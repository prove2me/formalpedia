-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.norm_proj_two_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:58:52.05265+00:00
-- url     : https://prove2.me/submissions/fadab238-24d2-4f13-ab40-28e142ca785a

import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
variable {K}
variable (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK

omit hK in
lemma hf_inner (v w : EuclideanSpace ℂ ι) : Hf v w = inner ℂ w v := by
  simp [Hf, PiLp.inner_apply]

lemma ez (k l : Fin (dK K)) : Hf (e K k) (e K l) = if k = l then 1 else 0 := by
  have him := hK _ (ob K k).2 _ (ob K l).2
  have hre : (Hf (e K k) (e K l)).re = if k = l then (1:ℝ) else 0 := by
    have h1 := orthonormal_iff_ite.mp (ob K).orthonormal k l
    have h2 : (Hf (e K k) (e K l)).re = @inner ℝ _ _ (ob K k) (ob K l) := by
      rw [Submodule.coe_inner]
      simp [Hf, e, PiLp.inner_apply, Complex.mul_re, mul_comm]
    rw [h2, h1]
  apply Complex.ext
  · rw [hre]; split <;> simp
  · unfold e; rw [him]; split <;> simp

lemma on_e : Orthonormal ℂ (e K) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [← hf_inner, ez hK j i]; by_cases h : i = j <;> simp [h, eq_comm]

omit hK in
lemma z_inner (k : Fin (dK K)) (v : EuclideanSpace ℂ ι) : z K k v = inner ℂ (e K k) v := hf_inner v (e K k)

lemma z_p1 (k : Fin (dK K)) (v : EuclideanSpace ℂ ι) : inner ℂ (e K k) (p1 K v) = z K k v := by
  unfold p1; rw [(on_e hK).inner_right_fintype]

lemma e_p2 (k : Fin (dK K)) (v : EuclideanSpace ℂ ι) : inner ℂ (e K k) (p2 K v) = 0 := by
  unfold p2; rw [inner_sub_right, z_p1 hK, z_inner, sub_self]

lemma p2_mem (v : EuclideanSpace ℂ ι) : p2 K v ∈ V2 K := by
  unfold V2
  rw [Submodule.mem_orthogonal]
  intro u hu
  unfold span1 at hu
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact e_p2 hK k v
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

omit hK in
lemma p1_mem (v : EuclideanSpace ℂ ι) : p1 K v ∈ span1 K := by
  unfold p1 span1
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma o12 (v w : EuclideanSpace ℂ ι) : inner ℂ (p1 K v) (p2 K w) = (0:ℂ) :=
  (p2_mem hK w) _ (p1_mem v)

lemma o21 (v w : EuclideanSpace ℂ ι) : inner ℂ (p2 K w) (p1 K v) = (0:ℂ) := by
  rw [← inner_conj_symm, o12 hK, map_zero]

lemma h11 (v w : EuclideanSpace ℂ ι) :
    Hf (p1 K v) (p1 K w) = ∑ k, z K k v * (starRingEnd ℂ) (z K k w) := by
  rw [hf_inner]
  conv_lhs => arg 2; unfold p1
  conv_lhs => arg 3; unfold p1
  rw [(on_e hK).inner_sum]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma hdec (v w : EuclideanSpace ℂ ι) :
    Hf v w = ∑ k, z K k v * (starRingEnd ℂ) (z K k w) + Hf (p2 K v) (p2 K w) := by
  rw [← h11 hK]
  have hv : v = p1 K v + p2 K v := by unfold p2; abel
  have hw : w = p1 K w + p2 K w := by unfold p2; abel
  conv_lhs => rw [hv, hw]
  simp only [hf_inner, inner_add_left, inner_add_right, o12 hK, o21 hK]
  ring

lemma nsq (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ k, ‖z K k v‖ ^ 2 + ‖p2 K v‖ ^ 2 := by
  have h := hdec hK v v
  have hs : ∀ x : EuclideanSpace ℂ ι, Hf x x = ((‖x‖^2 : ℝ) : ℂ) := fun x => by
    rw [hf_inner, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hs, hs] at h
  have h2 : ∑ k, z K k v * (starRingEnd ℂ) (z K k v) = ((∑ k, ‖z K k v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl fun k _ => Complex.mul_conj' _
  rw [h2] at h
  exact_mod_cast h

lemma sp (v : EuclideanSpace ℂ ι) : (V2 K).starProjection v = p2 K v := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (p2_mem hK v) ?_
  have : v - p2 K v = p1 K v := by unfold p2; abel
  rw [this]
  exact Submodule.le_orthogonal_orthogonal _ (p1_mem v)

lemma wm_inner (v w : EuclideanSpace ℂ ι) : inner ℂ (wmap K v) (wmap K w) = (inner ℂ (p2 K v) (p2 K w) : ℂ) := by
  have h : ∀ x : EuclideanSpace ℂ ι, ((V2 K).orthogonalProjectionOnto x : EuclideanSpace ℂ ι) = p2 K x := fun x => by
    rw [← sp hK]; rfl
  rw [← h, ← h, ← Submodule.coe_inner]
  exact (ob2 K).repr.inner_map_map _ _

lemma wm_norm (v : EuclideanSpace ℂ ι) : ‖wmap K v‖ = ‖p2 K v‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ (p2 K v), wm_inner hK]

theorem _root_.solution (v : EuclideanSpace ℂ ι) : ‖p2 K v‖ ≤ ‖v‖  := by
  have h := nsq hK v
  have : 0 ≤ ∑ k, ‖z K k v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp (by linarith)
