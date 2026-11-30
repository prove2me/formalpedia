-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.eq_linForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:46.651813+00:00
-- url     : https://prove2.me/submissions/f8ffb055-7b23-4c73-bf43-42704667c28b

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
theorem _root_.solution (k₀ : K) (hK : ∀ a : K, a = k₀) {f : MRingOver F ι}
    (hf : IsMultiHomog f fun _ => 1) :
    f = linForm fun p => coeff (Finsupp.single p 1) f := by
  classical
  have hsupp : ∀ m ∈ f.support, ∃ q : Σ k, ι k, m = Finsupp.single q 1 := by
    intro m hm
    have hs : ∑ i, m ⟨k₀, i⟩ = 1 := hf m hm k₀
    obtain ⟨a, -, ha0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun i => m ⟨k₀, i⟩) (by rw [hs]; exact one_ne_zero)
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => m ⟨k₀, i⟩) (Finset.mem_univ a)
    have ha : m ⟨k₀, a⟩ = 1 := by omega
    have hrest : ∑ x ∈ Finset.univ.erase a, m ⟨k₀, x⟩ = 0 := by omega
    have h0 : ∀ b, b ≠ a → m ⟨k₀, b⟩ = 0 := fun b hb =>
      Finset.sum_eq_zero_iff.1 hrest b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)
    refine ⟨⟨k₀, a⟩, ?_⟩
    ext ⟨k, b⟩
    have hk := hK k
    subst hk
    by_cases hb : b = a
    · subst hb; simp [ha]
    · rw [h0 b hb, Finsupp.single_apply, if_neg]
      intro h
      exact hb (sigma_mk_injective h).symm
  ext m
  rw [linForm_apply, coeff_sum]
  simp only [coeff_smul, coeff_X', smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ f.support
  · obtain ⟨q, rfl⟩ := hsupp m hm
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Finsupp.single_left_injective one_ne_zero h)
    · simp
  · rw [notMem_support_iff.1 hm]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h
    · subst h
      exact notMem_support_iff.1 hm
    · rfl
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
