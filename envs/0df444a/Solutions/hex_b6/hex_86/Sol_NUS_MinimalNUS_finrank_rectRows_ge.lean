-- Prove2me | solution 1 for NUS.MinimalNUS.finrank_rectRows_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:28:55.308423+00:00
-- url     : https://prove2.me/submissions/ae5e892e-199d-45b5-bf1d-65fcd52b0617

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_1d.hex_d7.Thm_NUS_MinimalNUS_rho_apply_eq_zero
import Theorems.hex_4f.hex_cc.Thm_NUS_MinimalNUS_sum_subtype_mul_eq_dot
import Theorems.hex_a2.hex_1d.Thm_NUS_MinimalNUS_const_on_sides
import Theorems.hex_f7.hex_25.Thm_NUS_MinimalNUS_rho_cast_dot


set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing)
    {X' Y' : Finset (Fin n)} (hX' : X'.Nonempty) (hY' : Y'.Nonempty)
    (hinv : ∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y')
    (hmin : ∀ X'' Y'', X'' ⊆ X' → Y'' ⊆ Y' → X''.Nonempty → Y''.Nonempty →
      (∀ t ∈ rectangle X'' Y'', P.μ t ∈ rectangle X'' Y'') → X'' = X' ∧ Y'' = Y') :
    (X' ∪ Y').card - 2 ≤ Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun t : ↑(rectangle X' Y') =>
        fun k : ↑(X' ∪ Y') => ((S.rho P t.1 k.1 : ℤ) : ℚ)))) := by
  classical
  let U := X' ∪ Y'
  let I := ↑(rectangle X' Y')
  let A : Matrix I ↑U ℚ := Matrix.of fun t k => ((S.rho P t.1 k.1 : ℤ) : ℚ)
  obtain ⟨ix, hix⟩ := hX'
  obtain ⟨iy, hiy⟩ := hY'
  have hkerle : Module.finrank ℚ (LinearMap.ker A.mulVecLin) ≤ 2 := by
    let ixU : ↑U := ⟨ix, Finset.mem_union_left _ hix⟩
    let iyU : ↑U := ⟨iy, Finset.mem_union_right _ hiy⟩
    let ev : LinearMap.ker A.mulVecLin →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun w => ![w.1 ixU, w.1 iyU]
        map_add' := by intro u v; funext j; fin_cases j <;> rfl
        map_smul' := by intro c w; funext j; fin_cases j <;> rfl }
    have hev : Function.Injective ev := by
      intro u v huv
      apply Subtype.ext
      funext k
      let W : Fin n → ℚ := fun z => if hz : z ∈ U then u.1 ⟨z, hz⟩ - v.1 ⟨z, hz⟩ else 0
      have horth : ∀ i ∈ X', ∀ j ∈ Y',
          pairSum W (P.μ s(i, j)) = pairSum W s(i, j) := by
        intro i hi j hj
        let t : I := ⟨s(i, j), i, hi, j, hj, rfl⟩
        obtain ⟨i', hi', j', hj', hEq⟩ := hinv s(i, j) ⟨i, hi, j, hj, rfl⟩
        have hsupp : ∀ z, z ∉ U → S.rho P s(i, j) z = 0 := by
          intro z hz
          apply rho_apply_eq_zero S P hEq
          · intro h; subst z; exact hz (Finset.mem_union_left _ hi)
          · intro h; subst z; exact hz (Finset.mem_union_right _ hj)
          · intro h; subst z; exact hz (Finset.mem_union_left _ hi')
          · intro h; subst z; exact hz (Finset.mem_union_right _ hj')
        have hu0 : ∑ z : ↑U, ((S.rho P s(i, j) z.1 : ℤ) : ℚ) * u.1 z = 0 := by
          have hz := congrFun (LinearMap.mem_ker.mp u.2) t
          change (∑ z : ↑U, ((S.rho P s(i, j) z.1 : ℤ) : ℚ) * u.1 z) = 0 at hz
          exact hz
        have hv0 : ∑ z : ↑U, ((S.rho P s(i, j) z.1 : ℤ) : ℚ) * v.1 z = 0 := by
          have hz := congrFun (LinearMap.mem_ker.mp v.2) t
          change (∑ z : ↑U, ((S.rho P s(i, j) z.1 : ℤ) : ℚ) * v.1 z) = 0 at hz
          exact hz
        have hdot : (fun z => ((S.rho P s(i, j) z : ℤ) : ℚ)) ⬝ᵥ W = 0 := by
          rw [← sum_subtype_mul_eq_dot hsupp W]
          calc ∑ z : ↑U, W z.1 * ((S.rho P s(i, j) z.1 : ℤ) : ℚ)
              = ∑ z : ↑U, (((S.rho P s(i, j) z.1 : ℤ) : ℚ) * u.1 z -
                  ((S.rho P s(i, j) z.1 : ℤ) : ℚ) * v.1 z) := by
                    apply Finset.sum_congr rfl
                    intro z hz
                    simp only [W, dif_pos z.2]
                    ring
            _ = 0 := by rw [Finset.sum_sub_distrib, hu0, hv0, sub_self]
        rw [S.rho_cast_dot P s(i, j), sub_eq_zero] at hdot
        exact hdot.symm
      have hc := const_on_sides S P ⟨ix, hix⟩ ⟨iy, hiy⟩ hinv hmin W horth
      have huv0 : ev u = ev v := huv
      have hx0 : u.1 ixU = v.1 ixU := by
        have := congrFun huv0 0
        simpa [ev] using this
      have hy0 : u.1 iyU = v.1 iyU := by
        have := congrFun huv0 1
        simpa [ev] using this
      have hkU : k.1 ∈ U := k.2
      rcases Finset.mem_union.mp hkU with hkX | hkY
      · have hh := hc.1 k.1 hkX ix hix
        have hWk : W k.1 = u.1 k - v.1 k := by simp [W, k.2]
        have hWix : W ix = u.1 ixU - v.1 ixU := by
          have hixU : ix ∈ U := Finset.mem_union_left Y' hix
          have heq : (⟨ix, hixU⟩ : ↑U) = ixU := Subtype.ext (by rfl)
          rw [show W ix = u.1 ⟨ix, hixU⟩ - v.1 ⟨ix, hixU⟩ by
            simp only [W, dif_pos hixU], heq]
        rw [hWk, hWix] at hh
        exact sub_eq_zero.mp (hh.trans (sub_eq_zero.mpr hx0))
      · have hh := hc.2 k.1 hkY iy hiy
        have hWk : W k.1 = u.1 k - v.1 k := by simp [W, k.2]
        have hWiy : W iy = u.1 iyU - v.1 iyU := by
          have hiyU : iy ∈ U := Finset.mem_union_right X' hiy
          have heq : (⟨iy, hiyU⟩ : ↑U) = iyU := Subtype.ext (by rfl)
          rw [show W iy = u.1 ⟨iy, hiyU⟩ - v.1 ⟨iy, hiyU⟩ by
            simp only [W, dif_pos hiyU], heq]
        rw [hWk, hWiy] at hh
        exact sub_eq_zero.mp (hh.trans (sub_eq_zero.mpr hy0))
    have hr := LinearMap.finrank_le_finrank_of_injective hev
    simpa [Module.finrank_pi] using hr
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdomain : Module.finrank ℚ (↑U → ℚ) = U.card := by simp
  rw [hdomain] at hrn
  have hrange : U.card - 2 ≤ Module.finrank ℚ (LinearMap.range A.mulVecLin) := by omega
  have hrank : A.rank = Module.finrank ℚ (LinearMap.range A.mulVecLin) := rfl
  rw [← hrank, A.rank_eq_finrank_span_row] at hrange
  change (X' ∪ Y').card - 2 ≤ Module.finrank ℚ
    (Submodule.span ℚ (Set.range (fun t : ↑(rectangle X' Y') =>
      fun k : ↑(X' ∪ Y') => ((S.rho P t.1 k.1 : ℤ) : ℚ)))) at hrange
  exact hrange
end NUS.MinimalNUS
