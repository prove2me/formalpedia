-- Prove2me | solution 1 for OptAbstention.TLA.proposition_F_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T10:54:15.28237+00:00
-- url     : https://prove2.me/submissions/b2860261-78d3-4110-9d3a-7114162715d1

import Mathlib
import Definitions.hex_ca.hex_a6.Def_OptAbstention_TLA_Empirical

namespace OptAbsAux

open OptAbstention.TLA

lemma card_sub_comm {Ω : Type*} [DecidableEq Ω] (M N : Multiset Ω)
    (h : Multiset.card M = Multiset.card N) :
    Multiset.card (N - M) = Multiset.card (M - N) := by
  have h1 := congrArg Multiset.card (Multiset.sub_add_inter M N)
  have h2 := congrArg Multiset.card (Multiset.sub_add_inter N M)
  rw [Multiset.card_add] at h1 h2
  rw [Multiset.inter_comm] at h2
  omega

lemma sum_abs {Ω : Type*} [DecidableEq Ω] (M N : Multiset Ω)
    (h : Multiset.card M = Multiset.card N) (F : Finset Ω)
    (hM : M.toFinset ⊆ F) (hN : N.toFinset ⊆ F) :
    ∑ v ∈ F, |((N.count v : ℝ)) - (M.count v : ℝ)| = 2 * (Multiset.card (M - N) : ℝ) := by
  have e : ∀ v, |((N.count v : ℝ)) - (M.count v : ℝ)| =
      (((N - M).count v + (M - N).count v : ℕ) : ℝ) := by
    intro v
    rw [Multiset.count_sub, Multiset.count_sub]
    rcases le_total (N.count v) (M.count v) with hle | hle
    · have h0 : N.count v - M.count v = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, zero_add, Nat.cast_sub hle, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    · have h0 : M.count v - N.count v = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, add_zero, Nat.cast_sub hle,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
  have cs : ∀ K : Multiset Ω, K.toFinset ⊆ F → ∑ v ∈ F, K.count v = Multiset.card K := by
    intro K hK
    rw [← Multiset.toFinset_sum_count_eq K]
    symm
    apply Finset.sum_subset hK
    intro x _ hx
    exact Multiset.count_eq_zero_of_notMem (fun hmem => hx (Multiset.mem_toFinset.mpr hmem))
  have s1 : (N - M).toFinset ⊆ F :=
    (Multiset.toFinset_subset.mpr (Multiset.subset_of_le tsub_le_self)).trans hN
  have s2 : (M - N).toFinset ⊆ F :=
    (Multiset.toFinset_subset.mpr (Multiset.subset_of_le tsub_le_self)).trans hM
  simp_rw [e]
  rw [← Nat.cast_sum, Finset.sum_add_distrib, cs _ s1, cs _ s2, card_sub_comm M N h]
  push_cast
  ring

lemma card_toMS {Ω : Type*} {n : ℕ} (T : Fin n → Ω) : Multiset.card (toMS T) = n := by
  simp [toMS]

open Classical in
lemma empTV_eq {Ω : Type*} (n : ℕ) (Scln S : Fin n → Ω) :
    empTV S Scln = (Multiset.card (toMS Scln - toMS S) : ℝ) / n := by
  unfold empTV
  have e : ∀ v, |((toMS S).count v : ℝ) / n - ((toMS Scln).count v : ℝ) / n| =
      |((toMS S).count v : ℝ) - ((toMS Scln).count v : ℝ)| / n := by
    intro v
    rw [← sub_div, abs_div, Nat.abs_cast]
  simp_rw [e]
  rw [← Finset.sum_div, sum_abs (toMS Scln) (toMS S) ((card_toMS _).trans (card_toMS _).symm) _
    (Multiset.toFinset_subset.mpr (Multiset.subset_of_le le_add_self))
    (Multiset.toFinset_subset.mpr (Multiset.subset_of_le le_self_add))]
  ring

end OptAbsAux

open OptAbstention.TLA

theorem solution {Ω : Type*} (n : ℕ) (hn : 1 ≤ n) (Scln S : Fin n → Ω) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsCorruption Scln S θ ↔ empTV S Scln ≤ θ := by
  classical
  rw [OptAbsAux.empTV_eq n Scln S]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hnpos]
  unfold IsCorruption
  constructor
  · rintro ⟨A, B, hA, hcard, hB, hS⟩
    have hle : toMS Scln - toMS S ≤ A := by
      rw [hS, Multiset.le_iff_count]
      intro a
      have h1 := Multiset.le_iff_count.mp hA a
      simp only [Multiset.count_sub, Multiset.count_add]
      omega
    have h1 := Multiset.card_le_card hle
    have h2 : ((⌊θ * n⌋₊ : ℕ) : ℝ) ≤ θ * n := Nat.floor_le (mul_nonneg hθ0 hnpos.le)
    have h3 : (Multiset.card (toMS Scln - toMS S) : ℝ) ≤ ((⌊θ * n⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast h1.trans hcard
    linarith
  · intro h
    refine ⟨toMS Scln - toMS S, toMS S - toMS Scln, tsub_le_self, Nat.le_floor h, ?_, ?_⟩
    · exact OptAbsAux.card_sub_comm _ _ ((OptAbsAux.card_toMS _).trans (OptAbsAux.card_toMS _).symm)
    · ext a
      simp only [Multiset.count_sub, Multiset.count_add]
      omega
