-- Prove2me | solution 1 for Formalism.L2.Ker.rf_crit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:25:31.668538+00:00
-- url     : https://prove2.me/submissions/592ef516-424e-4e8a-9343-c3da97b9f1f8

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (A B B₁ : AddSubgroup V) (hB : IsSemiChar H B α) (hB₁ : IsSelfDual H B₁)
    (h2 : B₁ ≤ (A ⊓ B₁) ⊔ (B ⊓ B₁)) {y : V} (hy : y ∈ B) (ho : ∀ t ∈ A ⊓ B₁, ∃ m : ℤ, altE H t y = (m : ℝ)) : y ∈ B₁ := by
  have hSD : dualLat H B₁ = B₁ := hB₁
  rw [← hSD]
  show ∀ t ∈ B₁, ∃ m : ℤ, altE H y t = (m : ℝ)
  intro t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 (h2 ht)
  have hadd : altE H y (a + b) = altE H y a + altE H y b := by simp [altE, map_add]
  have hanti : ∀ u v, altE H u v = - altE H v u := by
    intro u v
    simp only [altE]
    rw [hH v u, Complex.conj_im]
  obtain ⟨m, hm⟩ := ho a ha
  have sq : ∀ w ∈ B, α w ^ 2 = 1 := fun w hw => by rcases hB.1 w hw with h | h <;> simp [h]
  have hint : ∀ u ∈ B, ∀ v ∈ B, ∃ n : ℤ, altE H u v = n := by
    intro u hu v hv
    have e := hB.2 u hu v hv
    have h0 : (α (u + v)) ^ 2 = (α u) ^ 2 * (α v) ^ 2 *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (altE H u v : ℂ)) ^ 2 := by rw [e]; ring
    rw [sq _ (B.add_mem hu hv), sq u hu, sq v hv, one_mul, one_mul, ← Complex.exp_nat_mul] at h0
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h0.symm
    refine ⟨n, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (altE H u v : ℂ) = n := by
      apply mul_left_cancel₀ hne
      have := hn
      push_cast at this
      linear_combination this
    exact_mod_cast this
  obtain ⟨n, hn⟩ := hint y hy b (AddSubgroup.mem_inf.1 hb).1
  exact ⟨-m + n, by rw [hadd, hanti y a, hm, hn]; push_cast; ring⟩
