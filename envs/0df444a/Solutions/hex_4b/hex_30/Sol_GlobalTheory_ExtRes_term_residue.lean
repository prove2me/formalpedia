-- Prove2me | solution 1 for GlobalTheory.ExtRes.term_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:16.884695+00:00
-- url     : https://prove2.me/submissions/8e9dfd94-4c6e-4cc2-91f5-c0cc31613ff8

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_7c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtendStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplanesFactorStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.ExtRes
namespace GlobalTheory.ExtRes
theorem _root_.solution {k : ℕ} {K : Type} [DecidableEq K] (M : Finset K) (Ls : Finset (A0 k)) (v l : K → A0 k) (r : K → ℝ)
    (hl : ∀ a ∈ M, l a ∈ Ls) (hv : ∀ a ∈ M, v a = r a • l a) (hr : ∀ a ∈ M, r a ≠ 0)
    (hinj : Set.InjOn l M) (hLs : ∀ b ∈ Ls, ∀ b' ∈ Ls, b ≠ b' → ∀ t : ℝ, b' ≠ t • b)
    (c : ℂ) (l0 : A0 k) (hl0 : l0 ∈ Ls) (hl00 : l0 ≠ 0) (x : A0 k) (hx0 : ⟪x, l0⟫_ℝ = 0)
    (hx : ∀ l' ∈ Ls.erase l0, ⟪x, l'⟫_ℝ ≠ 0) :
    c * ((∏ a ∈ M, (r a : ℂ))⁻¹ * ∏ l' ∈ Ls \ M.image l, (⟪x, l'⟫_ℝ : ℂ)) =
      ((⟪l0, l0⟫_ℝ : ℂ) * ∏ l' ∈ Ls.erase l0, (⟪x, l'⟫_ℝ : ℂ)) *
        ∑ a ∈ M.filter (fun a => ∃ t : ℝ, v a = t • l0),
          c * ((⟪v a, l0⟫_ℝ : ℂ)⁻¹ * ∏ a' ∈ M.erase a, (⟪x, v a'⟫_ℝ : ℂ)⁻¹) := by
  have hsub : M.image l ⊆ Ls := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy; exact hl a ha
  have hfilt : ∀ a ∈ M, (∃ t : ℝ, v a = t • l0) ↔ l a = l0 := by
    intro a ha; constructor
    · rintro ⟨t, ht⟩; by_contra hne
      apply hLs l0 hl0 (l a) (hl a ha) (Ne.symm hne) ((r a)⁻¹ * t)
      rw [← smul_smul, ← ht, hv a ha, smul_smul, inv_mul_cancel₀ (hr a ha), one_smul]
    · intro h; exact ⟨r a, by rw [hv a ha, h]⟩
  by_cases hmem : l0 ∈ M.image l
  · obtain ⟨a0, ha0, hla0⟩ := Finset.mem_image.1 hmem
    have hF : M.filter (fun a => ∃ t : ℝ, v a = t • l0) = {a0} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
      · rintro ⟨ha, h⟩; exact hinj ha ha0 (((hfilt a ha).1 h).trans hla0.symm)
      · rintro rfl; exact ⟨ha0, (hfilt a ha0).2 hla0⟩
    rw [hF, Finset.sum_singleton]
    have himg : (M.erase a0).image l = (M.image l).erase l0 := by
      ext y; simp only [Finset.mem_image, Finset.mem_erase]; constructor
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
        exact ⟨fun h => hne (hinj ha ha0 (h.trans hla0.symm)), a, ha, rfl⟩
      · rintro ⟨hy, a, ha, rfl⟩
        exact ⟨a, ⟨fun h => hy (h ▸ hla0), ha⟩, rfl⟩
    have h1 : ∏ a ∈ M.erase a0, (⟪x, v a⟫_ℝ : ℂ) =
        (∏ a ∈ M.erase a0, (r a : ℂ)) * ∏ l' ∈ (M.image l).erase l0, (⟪x, l'⟫_ℝ : ℂ) := by
      rw [← himg, Finset.prod_image (fun a ha b hb h =>
        hinj (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) h), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a ha => ?_
      rw [hv a (Finset.mem_of_mem_erase ha), real_inner_smul_right]; push_cast; ring
    have hset : (Ls.erase l0) \ ((M.image l).erase l0) = Ls \ M.image l := by
      ext y; by_cases hy : y = l0
      · subst hy; simp [hmem]
      · simp [hy]
    have hsplit : ∏ l' ∈ Ls.erase l0, (⟪x, l'⟫_ℝ : ℂ) =
        (∏ l' ∈ Ls \ M.image l, (⟪x, l'⟫_ℝ : ℂ)) * ∏ l' ∈ (M.image l).erase l0, (⟪x, l'⟫_ℝ : ℂ) := by
      rw [← Finset.prod_sdiff (Finset.erase_subset_erase l0 hsub), hset]
    have hR : ∏ a ∈ M, (r a : ℂ) = r a0 * ∏ a ∈ M.erase a0, (r a : ℂ) :=
      (Finset.mul_prod_erase M _ ha0).symm
    have hva0 : ⟪v a0, l0⟫_ℝ = r a0 * ⟪l0, l0⟫_ℝ := by rw [hv a0 ha0, hla0, real_inner_smul_left]
    have hll : (⟪l0, l0⟫_ℝ : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; exact fun h => hl00 (inner_self_eq_zero.1 h)
    have hra0 : (r a0 : ℂ) ≠ 0 := by exact_mod_cast hr a0 ha0
    have hRe : ∏ a ∈ M.erase a0, (r a : ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a ha => by exact_mod_cast hr a (Finset.mem_of_mem_erase ha)
    have hIe : ∏ l' ∈ (M.image l).erase l0, (⟪x, l'⟫_ℝ : ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun y hy => by
        exact_mod_cast hx y (Finset.erase_subset_erase l0 hsub hy)
    rw [Finset.prod_inv_distrib, h1, hsplit, hR, hva0]
    push_cast
    field_simp
  · have hF : M.filter (fun a => ∃ t : ℝ, v a = t • l0) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro ha h; exact hmem (Finset.mem_image.2 ⟨a, ha, (hfilt a ha).1 h⟩)
    rw [hF, Finset.sum_empty, mul_zero,
      Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hl0, hmem⟩) (by simp [hx0]), mul_zero, mul_zero]
end GlobalTheory.ExtRes
