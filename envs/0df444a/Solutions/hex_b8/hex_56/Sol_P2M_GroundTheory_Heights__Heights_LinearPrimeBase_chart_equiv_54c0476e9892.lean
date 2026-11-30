-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chart_equiv_54c0476e9892
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:30.714452+00:00
-- url     : https://prove2.me/submissions/4a6120fd-5623-4d70-becb-83f35294bc6c

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
import Theorems.hex_b8.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_linPointMap_firstLin_666b492bcc97
import Theorems.hex_7d.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_exists_comb_dc2ce38c5f72
import Theorems.hex_41.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_firstLin_1e3e60a1e9e7
import Theorems.hex_bc.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_first_275705165f6e
import Theorems.hex_f9.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_second_124cd93d3bbf
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea
import Theorems.hex_9b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_second_61aadcd9a444


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeBase
theorem _root_.solution (α : T → k) (M : T → Fin 1 → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (c₁ c₂ : T) (h₁ : α c₁ ≠ 0) (h₂ : M c₂ 0 ≠ 0) (J : Ideal (MRing (stackedBlocks T)))
    (hJ₁ : graphFirst c₁ - 1 ∈ J) (hJ₂ : graphSecond c₂ - 1 ∈ J)
    (hJ : J ≤ Ideal.span {graphFirst c₁ - 1, graphSecond c₂ - 1}) :
    Nonempty ((MRing (stackedBlocks T) ⧸ (linPrime α M ⊔ J)) ≃+* k) := by
  classical
  set I := linPrime α M ⊔ J with hI
  set φ := chartEval α M (α c₁) (M c₂ 0) with hφ
  set mk := Ideal.Quotient.mk I with hmk

  have hV : ∀ h, linPointMap α M h = 0 → mk h = 0 := fun h hh =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (RingHom.mem_ker.mpr hh))
  have hB₁ : mk (graphFirst c₁) = 1 := by
    rw [← map_one mk]; exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right hJ₁)
  have hB₂ : mk (graphSecond c₂) = 1 := by
    rw [← map_one mk]; exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right hJ₂)
  set N : Submodule ℤ (MRing (stackedBlocks T) ⧸ I) :=
    Submodule.span ℤ (Set.range fun t => mk (graphFirst t)) with hN
  have hLin : ∀ n : T → ℤ, mk (firstLin n) ∈ N := fun n => by
    rw [firstLin, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

  have hD : ∀ s t, mk (graphFirst s) * mk (graphFirst t) ∈ N := fun s t => by
    obtain ⟨n, hn⟩ := exists_comb hα (α s * α t / α c₁)
    have key : α c₁ * (α s * α t / α c₁) = α s * α t := by field_simp
    have h0 := hV (graphFirst s * graphFirst t - graphFirst c₁ * firstLin n) (by
      rw [map_sub, map_mul, map_mul, LinPrimeExample.linPointMap_first, LinPrimeExample.linPointMap_first,
        LinPrimeExample.linPointMap_first, linPointMap_firstLin, hn]
      calc C (α s) * X none * (C (α t) * X none) - C (α c₁) * X none * (C (α s * α t / α c₁) * X none)
          = C (α s * α t - α c₁ * (α s * α t / α c₁)) * X none ^ 2 := by
            simp only [map_sub, map_mul]; ring
        _ = 0 := by rw [key, sub_self, map_zero, zero_mul])
    rw [map_sub, map_mul, map_mul, sub_eq_zero, hB₁, one_mul] at h0
    rw [h0]; exact hLin n

  have hE : ∀ t, mk (graphSecond t) ∈ N := fun t => by
    obtain ⟨n, hn⟩ := exists_comb hα (α c₁ * M t 0 / M c₂ 0)
    have key : M c₂ 0 * (α c₁ * M t 0 / M c₂ 0) = M t 0 * α c₁ := by field_simp
    have h0 := hV (graphSecond t * graphFirst c₁ - graphSecond c₂ * firstLin n) (by
      rw [map_sub, map_mul, map_mul, LinPrimeExample.linPointMap_first, LinPrimeExample.linPointMap_second,
        LinPrimeExample.linPointMap_second, linPointMap_firstLin, hn, Fin.sum_univ_one, Fin.sum_univ_one]
      calc C (M t 0) * (X (some (0 : Fin 1)) : MvPolynomial (Option (Fin 1)) k) * (C (α c₁) * X none) -
            C (M c₂ 0) * X (some (0 : Fin 1)) * (C (α c₁ * M t 0 / M c₂ 0) * X none)
          = C (M t 0 * α c₁ - M c₂ 0 * (α c₁ * M t 0 / M c₂ 0)) * (X (some (0 : Fin 1)) * X none) := by
            simp only [map_sub, map_mul]; ring
        _ = 0 := by rw [key, sub_self, map_zero, zero_mul])
    rw [map_sub, map_mul, map_mul, sub_eq_zero, hB₁, mul_one, hB₂, one_mul] at h0
    rw [h0]; exact hLin n
  have hMul : ∀ x y, x ∈ N → y ∈ N → x * y ∈ N := fun x y hx hy => by
    have hxy : x * y ∈ N * N := Submodule.mul_mem_mul hx hy
    rw [hN, Submodule.span_mul_span] at hxy
    refine (Submodule.span_le.mpr ?_) hxy
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact hD s t
  have hOne : (1 : MRing (stackedBlocks T) ⧸ I) ∈ N := hB₁ ▸ Submodule.subset_span ⟨c₁, rfl⟩

  have hAll : ∀ g, mk g ∈ N := fun g => by
    refine MvPolynomial.induction_on (motive := fun g => mk g ∈ N) g (fun a => ?_) (fun p q hp hq => ?_) (fun p v hp => ?_)
    · have hC : (C a : MRing (stackedBlocks T)) = (a : MRing (stackedBlocks T)) := eq_intCast C a
      rw [hC, map_intCast, ← zsmul_one]
      exact Submodule.smul_mem _ _ hOne
    · rw [map_add]; exact Submodule.add_mem _ hp hq
    · rw [map_mul]
      refine hMul _ _ hp ?_
      rcases v with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, t⟩
      · exact Submodule.subset_span ⟨t, rfl⟩
      · exact hE t

  have hIle : I ≤ RingHom.ker φ := by
    refine sup_le (fun x hx => ?_) (hJ.trans (Ideal.span_le.mpr ?_))
    · rw [linPrime, RingHom.mem_ker] at hx
      rw [RingHom.mem_ker]
      simp [hφ, chartEval, hx]
    · rintro x (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hφ, chartEval_first, mul_inv_cancel₀ h₁,
          sub_self]
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hφ, chartEval_second, mul_inv_cancel₀ h₂,
          sub_self]
  have hker : I = RingHom.ker φ := by
    apply le_antisymm hIle
    intro g hg
    rw [RingHom.mem_ker] at hg
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hAll g)
    have hn' : mk (firstLin n) = mk g := by
      rw [← hn, firstLin, map_sum]
      simp only [map_zsmul]
    have hd : g - firstLin n ∈ I := Ideal.Quotient.eq.mp hn'.symm
    have hd' : φ (g - firstLin n) = 0 := RingHom.mem_ker.mp (hIle hd)
    rw [map_sub, hg, zero_sub, neg_eq_zero, hφ, chartEval_firstLin] at hd'
    have hs : ∑ t, n t • α t = 0 := by
      rcases mul_eq_zero.mp hd' with h | h
      · exact h
      · exact absurd h (inv_ne_zero h₁)
    have hl : firstLin n ∈ I :=
      Ideal.mem_sup_left (RingHom.mem_ker.mpr (by rw [linPointMap_firstLin, hs, map_zero, zero_mul]))
    have := I.add_mem hd hl
    rwa [sub_add_cancel] at this
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨n, hn⟩ := exists_comb hα (y * α c₁)
    exact ⟨firstLin n, by rw [hφ, chartEval_firstLin, hn, mul_inv_cancel_right₀ h₁]⟩
  exact ⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩
end GroundTheory.Heights₂.Heights.LinearPrimeBase
