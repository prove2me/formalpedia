-- Prove2me | solution 1 for LenstraIP.Hyperplanes.latDet_eq_hgt_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:24:35.456858+00:00
-- url     : https://prove2.me/submissions/9b5214ee-f33b-49da-b537-eadfb7531ca4

import Definitions.hex_49.hex_e5.Def_KannanLattice_Core_Lattice
import Definitions.hex_ba.hex_d4.Def_LenstraIP_Hyperplanes_LatticeData
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open KannanLattice.Core InnerProductSpace

theorem aux_lat (k : ℕ) (b : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) (hb : LinearIndependent ℝ b) :
    LenstraIP.Hyperplanes.latDet b = LenstraIP.Hyperplanes.hgt b * KannanLattice.Core.latticeDet (b ∘ Fin.castSucc) := by
  have gsne : ∀ j, gramSchmidt ℝ b j ≠ 0 := fun j => gramSchmidt_ne_zero j hb
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+1))) = Fintype.card (Fin (k+1)) := by simp
  set e := gramSchmidtOrthonormalBasis hdim b with he
  have ev : ∀ j, e j = (‖gramSchmidt ℝ b j‖⁻¹ : ℝ) • gramSchmidt ℝ b j := by
    intro j
    rw [he, gramSchmidtOrthonormalBasis_apply]
    · rfl
    · unfold InnerProductSpace.gramSchmidtNormed
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (gsne j))) (gsne j)
  have inn : ∀ j, inner ℝ (e j) (b j) = ‖gramSchmidt ℝ b j‖ := by
    intro j
    have hbj : b j = gramSchmidt ℝ b j + ∑ i ∈ Finset.Iio j,
        (inner ℝ (gramSchmidt ℝ b i) (b j) / (‖gramSchmidt ℝ b i‖ : ℝ) ^ 2) • gramSchmidt ℝ b i := by
      exact gramSchmidt_def'' ℝ b j
    have : inner ℝ (gramSchmidt ℝ b j) (b j) = ‖gramSchmidt ℝ b j‖ ^ 2 := by
      conv_lhs => arg 3; rw [hbj]
      rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
      intro i hi
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hi).ne', mul_zero]
    rw [ev, real_inner_smul_left, this, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (gsne j))]
  have det1 : e.toBasis.det b = ∏ j, ‖gramSchmidt ℝ b j‖ := by
    rw [he, gramSchmidtOrthonormalBasis_det]
    exact Finset.prod_congr rfl fun j _ => by rw [← he]; exact inn j
  have det2 : LenstraIP.Hyperplanes.latDet b = ∏ j, ‖gramSchmidt ℝ b j‖ := by
    unfold LenstraIP.Hyperplanes.latDet
    set s := EuclideanSpace.basisFun (Fin (k+1)) ℝ with hs
    have m : (Matrix.of fun i j => b j i) = s.toBasis.toMatrix b := by
      ext i j
      rw [Matrix.of_apply, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, hs, EuclideanSpace.basisFun_repr]
    rw [m, ← Module.Basis.det_apply]
    have ch : s.toBasis.det b = s.toBasis.det e.toBasis * e.toBasis.det b := by
      have := s.toBasis.det.eq_smul_basis_det e.toBasis
      conv_lhs => rw [this]
      rfl
    have one : |s.toBasis.det e.toBasis| = 1 := by
      have := s.det_to_matrix_orthonormalBasis_real e
      rw [Module.Basis.det_apply]
      have e' : (e.toBasis : Fin (k+1) → EuclideanSpace ℝ (Fin (k+1))) = e := e.coe_toBasis
      rw [e']
      rcases this with h | h <;> (try rw [Module.Basis.det_apply] at h) <;> rw [h] <;> simp
    rw [ch, abs_mul, one, one_mul, det1, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
  have res : ∀ j : Fin k, gramSchmidt ℝ (b ∘ Fin.castSucc) j = gramSchmidt ℝ b j.castSucc := by
    have : ∀ m : ℕ, ∀ j : Fin k, j.val = m → gramSchmidt ℝ (b ∘ Fin.castSucc) j = gramSchmidt ℝ b j.castSucc := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro j hj
        rw [gramSchmidt_def, gramSchmidt_def ℝ b]
        have img : Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb := by
          rw [Fin.map_castSuccEmb_Iio]
        rw [img, Finset.sum_map]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have : i.val < m := by
          have h : i < j := Finset.mem_Iio.mp hi
          have h' : i.val < j.val := h
          omega
        rw [ih i.val this i rfl]
        rfl
    exact fun j => this _ j rfl
  have hgt' : LenstraIP.Hyperplanes.hgt b = ‖gramSchmidt ℝ b (Fin.last k)‖ := by
    unfold LenstraIP.Hyperplanes.hgt LenstraIP.Hyperplanes.hyperplane
    set W := Submodule.span ℝ (Set.range (b ∘ Fin.castSucc)) with hW
    set g := gramSchmidt ℝ b (Fin.last k) with hg
    have set1 : Set.range (b ∘ Fin.castSucc) = b '' Set.Iio (Fin.last k) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i.castPred (ne_of_lt hi), ?_⟩
        simp
    have diff : b (Fin.last k) - g ∈ W := by
      have h := gramSchmidt_def'' ℝ b (Fin.last k)
      rw [← hg] at h
      have : b (Fin.last k) - g = ∑ i ∈ Finset.Iio (Fin.last k),
          (inner ℝ (gramSchmidt ℝ b i) (b (Fin.last k)) / (‖gramSchmidt ℝ b i‖ : ℝ) ^ 2) • gramSchmidt ℝ b i := by
        conv_lhs => arg 1; rw [h]
        exact add_sub_cancel_left _ _
      rw [this]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      have h1 : gramSchmidt ℝ b i ∈ Submodule.span ℝ (b '' Set.Iio (Fin.last k)) :=
        gramSchmidt_mem_span ℝ b (le_refl i) |> fun h => by
          refine Submodule.span_mono (Set.image_mono fun x hx => ?_) h
          exact lt_of_le_of_lt hx (Finset.mem_Iio.mp hi)
      rwa [← set1] at h1
    have orth : ∀ w ∈ W, inner ℝ g w = 0 := by
      intro w hw
      rw [hW, set1, ← span_gramSchmidt_Iio ℝ b] at hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        exact gramSchmidt_orthogonal ℝ b (ne_of_gt hi)
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
    refine le_antisymm ?_ ?_
    · have := Metric.infDist_le_dist_of_mem (x := b (Fin.last k)) (s := (W : Set (EuclideanSpace ℝ (Fin (k+1))))) diff
      rwa [dist_eq_norm, sub_sub_cancel] at this
    · refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun w hw => ?_
      rw [dist_eq_norm]
      have e1 : b (Fin.last k) - w = g + (b (Fin.last k) - g - w) := by abel
      have o : inner ℝ g (b (Fin.last k) - g - w) = 0 := orth _ (W.sub_mem diff hw)
      have pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ o
      rw [← e1] at pyth
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      nlinarith [norm_nonneg (b (Fin.last k) - g - w), pyth]
  rw [det2, hgt', Fin.prod_univ_castSucc, mul_comm]
  congr 1
  unfold KannanLattice.Core.latticeDet KannanLattice.Core.gsLen
  exact Finset.prod_congr rfl fun j _ => by rw [res]
end

open KannanLattice.Core
namespace LenstraIP.Hyperplanes

/-- Lenstra (1983), §1, p. 540, (11): `d(L) = h · d(L′)`, where `L′ = Σ_{i<n} ℤ bᵢ`, `h` is the
distance of `bₙ` to `H = Σ_{i<n} ℝ bᵢ`, and `d(L′)` is the `(n−1)`-volume of the fundamental
parallelepiped of `b₁, …, bₙ₋₁` (the product of their Gram–Schmidt lengths). -/
theorem _root_.solution (k : ℕ) (b : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)))
    (hb : LinearIndependent ℝ b) :
    latDet b = hgt b * latticeDet (b ∘ Fin.castSucc)  := by
  exact aux_lat k b hb


end LenstraIP.Hyperplanes

