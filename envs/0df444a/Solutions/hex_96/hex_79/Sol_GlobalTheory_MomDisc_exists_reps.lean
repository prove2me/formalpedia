-- Prove2me | solution 1 for GlobalTheory.MomDisc.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:53:26.257321+00:00
-- url     : https://prove2.me/submissions/7a07ae1c-997f-41d0-bb3f-95de1f6e2319

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
namespace GlobalTheory.MomDisc
theorem _root_.solution (L L' : PeriodPair) (N : ℕ) (hN0 : N ≠ 0) (hLL : L.lattice ≤ L'.lattice)
    (hN : ∀ x ∈ L'.lattice, (N : ℂ) * x ∈ L.lattice) :
    ∃ T : Finset ℂ, (∀ t ∈ T, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
      (∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ L.lattice → t = t') ∧
      ∀ x ∈ L'.lattice, x ∈ L.lattice ∨ ∃ t ∈ T, x - t ∈ L.lattice := by
  classical
  have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  let F : Finset ℂ := ((Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N)).image
    (fun ij : ℤ × ℤ => ((ij.1 : ℂ) * L.ω₁ + (ij.2 : ℂ) * L.ω₂) / N)
  have hF : ∀ x ∈ L'.lattice, ∃ f ∈ F, x - f ∈ L.lattice := by
    intro x hx
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hN x hx)
    refine ⟨(((a % (N : ℤ) : ℤ) : ℂ) * L.ω₁ + ((b % (N : ℤ) : ℤ) : ℂ) * L.ω₂) / N, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨(a % (N : ℤ), b % (N : ℤ)), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨Int.emod_nonneg _ hNz.ne', Int.emod_lt_of_pos _ hNz⟩,
        ⟨Int.emod_nonneg _ hNz.ne', Int.emod_lt_of_pos _ hNz⟩⟩
    · refine PeriodPair.mem_lattice.mpr ⟨a / (N : ℤ), b / (N : ℤ), ?_⟩
      have ea : (a : ℂ) = (N : ℂ) * ((a / (N : ℤ) : ℤ) : ℂ) + ((a % (N : ℤ) : ℤ) : ℂ) := by
        have h := Int.ediv_mul_add_emod a N
        exact_mod_cast (by linear_combination -h : a = (N : ℤ) * (a / (N : ℤ)) + a % (N : ℤ))
      have eb : (b : ℂ) = (N : ℂ) * ((b / (N : ℤ) : ℤ) : ℂ) + ((b % (N : ℤ) : ℤ) : ℂ) := by
        have h := Int.ediv_mul_add_emod b N
        exact_mod_cast (by linear_combination -h : b = (N : ℤ) * (b / (N : ℤ)) + b % (N : ℤ))
      have hx' : x = ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) / N :=
        eq_div_of_mul_eq hNc (by rw [hab]; ring)
      rw [hx', ea, eb, div_sub_div_same, eq_div_iff hNc]
      ring
  let S := L.lattice.toAddSubgroup
  let r : ℂ → ℂ := fun f => Quotient.out (QuotientAddGroup.mk f : ℂ ⧸ S)
  have hr : ∀ f, f - r f ∈ L.lattice := by
    intro f
    have e : (QuotientAddGroup.mk (r f) : ℂ ⧸ S) = QuotientAddGroup.mk f := Quotient.out_eq _
    have h : -(r f) + f ∈ L.lattice := QuotientAddGroup.eq.mp e
    convert h using 1; ring
  have hr2 : ∀ f g, f - g ∈ L.lattice → r f = r g := by
    intro f g h
    have e : (QuotientAddGroup.mk f : ℂ ⧸ S) = QuotientAddGroup.mk g := by
      apply QuotientAddGroup.eq.mpr
      have h' : -f + g ∈ L.lattice := by convert neg_mem h using 1; ring
      exact h'
    exact congrArg Quotient.out e
  refine ⟨(F.filter (fun f => f ∈ L'.lattice ∧ f ∉ L.lattice)).image r, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨-, hf1, hf2⟩ := Finset.mem_filter.mp hf
    refine ⟨?_, ?_⟩
    · have h := sub_mem hf1 (hLL (hr f))
      convert h using 1; ring
    · intro h
      apply hf2
      have h' := add_mem (hr f) h
      convert h' using 1; ring
  · intro t ht t' ht' h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp ht'
    apply hr2
    have h' := add_mem (add_mem (hr f) h) (neg_mem (hr g))
    convert h' using 1; ring
  · intro x hx
    by_cases hxL : x ∈ L.lattice
    · exact Or.inl hxL
    · right
      obtain ⟨f, hfF, hxf⟩ := hF x hx
      refine ⟨r f, Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hfF, ?_, ?_⟩, rfl⟩, ?_⟩
      · have h := sub_mem hx (hLL hxf)
        convert h using 1; ring
      · intro hf
        apply hxL
        have h := add_mem hxf hf
        convert h using 1; ring
      · have h := add_mem hxf (hr f)
        convert h using 1; ring
end GlobalTheory.MomDisc
