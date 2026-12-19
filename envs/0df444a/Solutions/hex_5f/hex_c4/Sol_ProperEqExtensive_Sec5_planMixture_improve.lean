-- Prove2me | solution 1 for ProperEqExtensive.Sec5.planMixture_improve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:56:38.513785+00:00
-- url     : https://prove2.me/submissions/6135689a-5800-4a17-acac-27f2ad0b8c95

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained
import Theorems.hex_f5.hex_47.Thm_ProperEqExtensive_Sec21_seqPoly_eq_hull
import Theorems.hex_db.hex_20.Thm_ProperEqExtensive_Sec5_planMixture_seqProperBR

namespace ProperEqExtensive.PMI

open ProperEqExtensive TFDP Classical

variable (T : TFDP)

lemma pure_mem {s : Fin T.m → ℝ} (hs : s ∈ T.pure) : s ∈ T.seqPoly := by
  unfold TFDP.pure at hs
  rw [Finset.mem_image] at hs
  obtain ⟨b, hb, rfl⟩ := hs
  exact (Finset.mem_filter.1 hb).2

lemma ip_le_ustar (u : Fin T.m → ℝ) {y : Fin T.m → ℝ} (hy : y ∈ T.seqPoly) (τ : Fin T.m)
    (hyτ : y τ = 1) : ip u y ≤ T.ustar u τ := by
  obtain ⟨x, -, -, hval, hmax⟩ := Sec4.ustar_attained T u τ
  rw [← hval]; exact hmax y hy hyτ

theorem main (u : Fin T.m → ℝ) (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ)
    (hb : ∀ σ, b σ ∈ T.pureThrough σ)
    (hnot : ¬ ((∀ σ, ip u (b σ) = T.ustar u σ) ∧
      ∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ)) :
    ∃ (π' : Fin T.m ≃ Fin T.m) (b' : Fin T.m → Fin T.m → ℝ), (∀ σ, b' σ ∈ T.pureThrough σ) ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∑ σ, η ^ (π σ : ℕ) * ip u (b σ) < ∑ σ, η ^ (π' σ : ℕ) * ip u (b' σ) := by
  have hle : ∀ σ, ip u (b σ) ≤ T.ustar u σ := fun σ =>
    ip_le_ustar T u (pure_mem T (Finset.mem_filter.1 (hb σ)).1) σ (Finset.mem_filter.1 (hb σ)).2
  by_cases hopt : ∀ σ, ip u (b σ) = T.ustar u σ
  · -- optimal plans, inconsistent ranking: swap the two offending ranks
    have hinc : ¬ ∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ := fun h => hnot ⟨hopt, h⟩
    push_neg at hinc
    obtain ⟨σ, σ', hlt, hπ⟩ := hinc
    have hne : σ ≠ σ' := by rintro rfl; exact lt_irrefl _ hlt
    have hπlt : π σ < π σ' := lt_of_le_of_ne hπ (fun h => hne (π.injective h))
    refine ⟨(Equiv.swap σ σ').trans π, b, hb, fun η hη0 hη1 => ?_⟩
    have hsplit : ∀ f : Fin T.m → ℝ, ∑ τ, f τ = f σ + f σ' + ∑ τ ∈ (Finset.univ.erase σ).erase σ', f τ :=
      fun f => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ σ'⟩)]; ring
    rw [hsplit (fun τ => η ^ (π τ : ℕ) * ip u (b τ)),
      hsplit (fun τ => η ^ (((Equiv.swap σ σ').trans π) τ : ℕ) * ip u (b τ))]
    have hrest : ∑ τ ∈ (Finset.univ.erase σ).erase σ',
        η ^ (((Equiv.swap σ σ').trans π) τ : ℕ) * ip u (b τ) =
        ∑ τ ∈ (Finset.univ.erase σ).erase σ', η ^ (π τ : ℕ) * ip u (b τ) := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have h1 : τ ≠ σ' := (Finset.mem_erase.1 hτ).1
      have h2 : τ ≠ σ := (Finset.mem_erase.1 (Finset.mem_erase.1 hτ).2).1
      simp [Equiv.swap_apply_of_ne_of_ne h2 h1]
    rw [hrest]
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hopt σ, hopt σ']
    have hpow : η ^ (π σ' : ℕ) < η ^ (π σ : ℕ) :=
      pow_lt_pow_right_of_lt_one₀ hη0 hη1 (Fin.lt_def.1 hπlt)
    nlinarith
  · -- some plan is suboptimal: replace it by an optimal plan through the same sequence
    push_neg at hopt
    obtain ⟨σ, hσ⟩ := hopt
    have hσlt : ip u (b σ) < T.ustar u σ := lt_of_le_of_ne (hle σ) hσ
    obtain ⟨-, ⟨π0, b0, hb0, -⟩⟩ := Sec5.planMixture_seqProperBR T u
    refine ⟨π, Function.update b σ (b0 σ), fun τ => ?_, fun η hη0 hη1 => ?_⟩
    · by_cases h : τ = σ
      · subst h; simpa using (hb0 τ).1
      · simpa [Function.update_of_ne h] using hb τ
    · apply Finset.sum_lt_sum
      · intro τ _
        by_cases h : τ = σ
        · subst h; simp only [Function.update_self]
          rw [(hb0 τ).2]; exact mul_le_mul_of_nonneg_left (hle τ) (pow_nonneg hη0.le _)
        · simp [Function.update_of_ne h]
      · refine ⟨σ, Finset.mem_univ _, ?_⟩
        simp only [Function.update_self]
        rw [(hb0 σ).2]
        exact mul_lt_mul_of_pos_left hσlt (pow_pos hη0 _)

end ProperEqExtensive.PMI

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ)
    (hb : ∀ σ, b σ ∈ T.pureThrough σ)
    (hnot : ¬ ((∀ σ, ip u (b σ) = T.ustar u σ) ∧
      ∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ)) :
    ∃ (π' : Fin T.m ≃ Fin T.m) (b' : Fin T.m → Fin T.m → ℝ), (∀ σ, b' σ ∈ T.pureThrough σ) ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∑ σ, η ^ (π σ : ℕ) * ip u (b σ) < ∑ σ, η ^ (π' σ : ℕ) * ip u (b' σ) :=
  ProperEqExtensive.PMI.main T u π b hb hnot
