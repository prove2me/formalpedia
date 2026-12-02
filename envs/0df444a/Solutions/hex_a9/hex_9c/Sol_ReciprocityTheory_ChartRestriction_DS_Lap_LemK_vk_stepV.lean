-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vk_stepV
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:17:23.690237+00:00
-- url     : https://prove2.me/submissions/f96c55b2-f6fd-433c-b8d6-584933b0ff1c

import Definitions.hex_16.hex_61.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaProductIdentity
import Definitions.hex_f4.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VkGenSubStable
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ M) (lam : Fin n → ℝ) (φ : M)
    (hlow : ∀ a b, b < a → E a b φ = 0) (hdiag : ∀ a, E a a φ = ((lam a + rho n a : ℝ) : ℂ) • φ)
    (t : Fin n) :
    (eeV E - ((thV lam t : ℝ) : ℂ) • 1) (Pi.single t φ) =
      ∑ d ∈ Ioi t, tensV E t d (Pi.single d φ)  := by
  funext c
  simp [eeV, tensV, prj, Finset.sum_apply, Pi.single_apply]
  have h1 : ∑ x, (E x c) (if x = t then φ else 0) = E t c φ := by
    simp [apply_ite, Finset.sum_ite_eq']
  rw [h1]
  have hR : ∀ d ∈ Finset.Ioi t, ((E t d) (if c = d then φ else 0) + (if c = t then (LinearMap.proj d : (Fin n → M) →ₗ[ℂ] M) else 0) (Pi.single d φ))
      = (if c = d then E t d φ else 0) + (if c = t then φ else 0) := by
    intro d hd
    by_cases hcd : c = d
    · subst hcd
      by_cases hct : c = t <;> simp [hct]
    · by_cases hct : c = t <;> simp [hcd, hct] <;> (split_ifs <;> simp)
  rw [Finset.sum_congr rfl hR, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const]
  rcases lt_trichotomy c t with h | h | h
  · have hne : c ≠ t := h.ne
    have hn : c ∉ Finset.Ioi t := by simp [not_lt.mpr h.le]
    rw [hlow t c h]
    simp [hne, hn]
  · subst h
    have hn : c ∉ Finset.Ioi c := by simp
    have hc : ((n - 1 - (c : ℕ) : ℕ) : ℂ) = (n : ℂ) - 1 - (c : ℕ) := by
      have := c.isLt
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    simp only [hn, if_false, zero_add, if_true, Fin.card_Ioi, hdiag]
    have hs : ((n - 1 - (c : ℕ) : ℕ) • φ) = (((n : ℂ) - 1 - (c : ℕ)) • φ) := by
      rw [← hc, Nat.cast_smul_eq_nsmul]
    rw [hs, ← Complex.coe_smul (thV lam c), ← sub_smul]
    congr 1
    simp [DS.rho, thV]
    push_cast
    ring
  · have hne : c ≠ t := h.ne'
    have hn : c ∈ Finset.Ioi t := by simpa using h
    simp [hne, hn]

