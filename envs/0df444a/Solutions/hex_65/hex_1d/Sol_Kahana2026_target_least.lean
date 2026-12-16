-- Prove2me | solution 1 for Kahana2026.target_least
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:31:18.233939+00:00
-- url     : https://prove2.me/submissions/539e8bf9-176d-47e4-8449-0f12a61b9af6

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib
namespace Kahana2026

open Finset

theorem _root_.solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a) (i : I) :
    rrsOf (Fintype.card I) m (rv u i) ≤ tau u i ∧
    (∃ h ∈ Finset.Icc 1 m, (h : ℝ) * propShare u i ≤ pre (rv u i) h + ((h : ℝ) - 1) * tau u i) ∧
    ∀ lam : ℝ, rrsOf (Fintype.card I) m (rv u i) ≤ lam →
      (∃ h ∈ Finset.Icc 1 m, (h : ℝ) * propShare u i ≤ pre (rv u i) h + ((h : ℝ) - 1) * lam) →
      tau u i ≤ lam := by
  have hpk : ∀ t, 0 ≤ peak u i t := fun t => by
    unfold peak
    exact le_trans (hu i t (Classical.arbitrary _)) (Finset.le_sup' (u i t) (Finset.mem_univ _))
  have hpre : pre (rv u i) m = ∑ t, peak u i t := by
    unfold pre rv
    rw [Finset.sum_range (fun j => if h : j < m then peak u i (ranking u i ⟨j, h⟩) else 0)]
    simp only [Fin.is_lt, dite_true, Fin.eta]
    exact Equiv.sum_comp (ranking u i) (peak u i)
  have hn1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hPS : (Fintype.card I : ℝ) * propShare u i = ∑ t, peak u i t := by
    unfold propShare; field_simp
  have hP0 : 0 ≤ propShare u i := by
    unfold propShare; exact div_nonneg (Finset.sum_nonneg fun t _ => hpk t) (Nat.cast_nonneg _)
  unfold tau targetOf
  set v := rv u i with hv
  set P := propShare u i with hP
  have hpre1 : pre v 1 = v 0 := by simp [pre]
  have hm1 : ¬ 2 ≤ m → P ≤ v 0 := by
    intro h2
    have hm : m = 1 := by have := NeZero.ne m; omega
    have hpv : pre v 1 = ∑ t, peak u i t := by
      have e : pre v 1 = pre v m := by rw [hm]
      rw [e, hpre]
    rw [← hpre1, hpv, ← hPS]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact le_max_left _ _
    · exact le_rfl
  · split_ifs with h1 h2
    · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 (NeZero.ne m)⟩,
        by rw [hpre1]; simpa using h1⟩
    · obtain ⟨h, hh, heq⟩ :=
        Finset.exists_mem_eq_inf' ⟨2, Finset.mem_Icc.2 ⟨le_rfl, h2⟩⟩ (ratio v P)
      have hh1 := Finset.mem_Icc.1 hh
      refine ⟨h, Finset.mem_Icc.2 ⟨by omega, hh1.2⟩, ?_⟩
      have hh2 : (2:ℝ) ≤ h := by exact_mod_cast hh1.1
      have hr := le_trans (le_of_eq heq.symm) (le_max_right (rrsOf (Fintype.card I) m v) _)
      have hrat : ratio v P h * ((h:ℝ) - 1) = (h:ℝ) * P - pre v h := by
        unfold ratio; exact div_mul_cancel₀ _ (ne_of_gt (by linarith : (0:ℝ) < (h:ℝ) - 1))
      have hr2 := mul_le_mul_of_nonneg_right hr (by linarith : (0:ℝ) ≤ (h:ℝ) - 1)
      nlinarith [hr2, hrat]
    · exact absurd (hm1 h2) h1
  · rintro lam hlam ⟨h, hh, hineq⟩
    split_ifs with h1 h2
    · exact hlam
    · refine max_le hlam ?_
      have hh1 := Finset.mem_Icc.1 hh
      by_cases hh2 : h = 1
      · subst hh2; exfalso; apply h1; simpa [hpre1] using hineq
      · have h2' : 2 ≤ h := by omega
        refine le_trans (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨h2', hh1.2⟩)) ?_
        unfold ratio
        have : (2:ℝ) ≤ h := by exact_mod_cast h2'
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hineq]
    · exact hlam

end Kahana2026

