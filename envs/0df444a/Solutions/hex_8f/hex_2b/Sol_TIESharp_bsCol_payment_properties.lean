-- Prove2me | solution 1 for TIESharp.bsCol_payment_properties
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T06:57:41.646433+00:00
-- url     : https://prove2.me/submissions/77bc4917-b1be-4a4d-813f-173239158767

import Mathlib
import Definitions.hex_55.hex_34.Def_TIESharp_bsCol

set_option autoImplicit false

namespace TIESharpWork
open TIESharp

variable {n : ℕ}

lemma mu_nonneg [Nonempty (Fin n)] {c : Fin n → ℝ} (hc : ∀ a, 0 ≤ c a) : 0 ≤ ⨅ k, c k :=
  le_ciInf hc

lemma mu_le (c : Fin n → ℝ) (k : Fin n) : (⨅ k, c k) ≤ c k :=
  ciInf_le (Finite.bddBelow_range _) k

lemma bs_nonneg (c : Fin n → ℝ) (i : Fin n) : 0 ≤ bsCol c i := by
  unfold bsCol
  split_ifs <;> positivity

lemma bs_sum [Nonempty (Fin n)] {c : Fin n → ℝ} (hc : ∀ a, 0 ≤ c a) :
    (∑ k, bsCol c k) = 1 := by
  obtain ⟨k0, hk0⟩ := exists_eq_ciInf_of_finite (f := c)
  unfold bsCol
  by_cases hμ : (⨅ k, c k) = 0
  · simp only [hμ, if_true]
    rw [← Finset.sum_div, Finset.sum_boole]
    have : (Finset.univ.filter (fun k => c k = 0)).card ≠ 0 := by
      rw [Finset.card_ne_zero]; exact ⟨k0, by simp [hk0, hμ]⟩
    field_simp
  · simp only [hμ, if_false]
    rw [← Finset.sum_div, ← Finset.sum_filter]
    have hpos : 0 < (c k0)⁻¹ ^ 2 := by
      have : 0 < c k0 := by
        rw [hk0]; exact lt_of_le_of_ne (mu_nonneg hc) (Ne.symm hμ)
      positivity
    have hmem : k0 ∈ Finset.univ.filter (fun k => c k ≤ 2 * ⨅ k', c k') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk0]
      linarith [mu_nonneg hc]
    have : 0 < ∑ k ∈ Finset.univ.filter (fun k => c k ≤ 2 * ⨅ k', c k'), (c k)⁻¹ ^ 2 :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun k => (c k)⁻¹ ^ 2) (fun k _ => by positivity) hmem)
    exact div_self this.ne'

lemma bs_le_one [Nonempty (Fin n)] {c : Fin n → ℝ} (hc : ∀ a, 0 ≤ c a) (i : Fin n) :
    bsCol c i ≤ 1 := by
  rw [← bs_sum hc]
  exact Finset.single_le_sum (fun k _ => bs_nonneg c k) (Finset.mem_univ i)


lemma upd_nonneg {c : Fin n → ℝ} (hc : ∀ a, 0 ≤ c a) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    ∀ a, 0 ≤ Function.update c i s a := by
  intro a; by_cases h : a = i
  · subst h; simpa using hs
  · simpa [Function.update_of_ne h] using hc a

/-- the numerator vanishes when the own cost is nonzero and the minimum is zero -/
lemma bs_zero_of_mu_zero (c : Fin n → ℝ) (i : Fin n) (hμ : (⨅ k, c k) = 0) (hi : c i ≠ 0) :
    bsCol c i = 0 := by
  unfold bsCol; simp [hμ, hi]

lemma bs_zero_of_gt (c : Fin n → ℝ) (i : Fin n) (hi : ¬ c i ≤ 2 * ⨅ k, c k) (hci : c i ≠ 0) :
    bsCol c i = 0 := by
  unfold bsCol; split_ifs <;> simp_all

lemma bs_cutoff [Nonempty (Fin n)] {c : Fin n → ℝ} (i j : Fin n) (hji : j ≠ i)
    {u : ℝ} (hu : 0 < u) (hcj : 2 * c j < u) :
    bsCol (Function.update c i u) i = 0 := by
  apply bs_zero_of_gt _ _ _ (by simpa using hu.ne')
  have := mu_le (Function.update c i u) j
  rw [Function.update_of_ne hji] at this
  simp only [Function.update_self]
  linarith

lemma bs_antitone [Nonempty (Fin n)] {c : Fin n → ℝ} (hc : ∀ a, 0 ≤ c a) (i : Fin n) :
    AntitoneOn (fun s => bsCol (Function.update c i s) i) (Set.Ici 0) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  simp only
  set ds := Function.update c i s with hds_def
  set dt := Function.update c i t with hdt_def
  have hds := upd_nonneg hc i hs
  have hdt := upd_nonneg hc i ht
  have hmono : (⨅ k, ds k) ≤ ⨅ k, dt k := by
    refine ciInf_mono (Finite.bddBelow_range _) fun k => ?_
    by_cases h : k = i
    · subst h; simp [ds, dt, hst]
    · simp [ds, dt, Function.update_of_ne h]
  have hdsi : ds i = s := by simp [ds]
  have hdti : dt i = t := by simp [dt]
  have hother : ∀ k, k ≠ i → ds k = dt k := by
    intro k hk; simp [ds, dt, Function.update_of_ne hk]
  rcases hs.eq_or_lt with hs0 | hspos
  · -- s = 0
    subst hs0
    rcases ht.eq_or_lt with ht0 | htpos
    · subst ht0; exact le_rfl
    by_cases hμt : (⨅ k, dt k) = 0
    · rw [bs_zero_of_mu_zero dt i hμt (by rw [hdti]; exact htpos.ne')]
      exact bs_nonneg _ _
    · -- no other zero cost, so `ds` has the single zero `i` and probability one
      have hμtpos : 0 < ⨅ k, dt k := lt_of_le_of_ne (mu_nonneg hdt) (Ne.symm hμt)
      have hμs : (⨅ k, ds k) = 0 :=
        le_antisymm (by have := mu_le ds i; rwa [hdsi] at this) (mu_nonneg hds)
      have hfilter : Finset.univ.filter (fun k => ds k = 0) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk; by_contra hki
          have := mu_le dt k
          rw [← hother k hki, hk] at this
          linarith
        · rintro rfl; exact hdsi
      have hone : bsCol ds i = 1 := by
        unfold bsCol; simp [hμs, hdsi, hfilter]
      rw [hone]; exact bs_le_one hdt i
  · -- s > 0
    by_cases hμt : (⨅ k, dt k) = 0
    · rw [bs_zero_of_mu_zero dt i hμt (by rw [hdti]; linarith)]
      exact bs_nonneg _ _
    have hμtpos : 0 < ⨅ k, dt k := lt_of_le_of_ne (mu_nonneg hdt) (Ne.symm hμt)
    by_cases htcut : dt i ≤ 2 * ⨅ k, dt k
    swap
    · rw [bs_zero_of_gt dt i htcut (by rw [hdti]; linarith)]
      exact bs_nonneg _ _
    rw [hdti] at htcut
    -- s is eligible for `ds`
    have hscut : s / 2 ≤ ⨅ k, ds k := by
      refine le_ciInf fun k => ?_
      by_cases hk : k = i
      · subst hk; rw [hdsi]; linarith
      · rw [hother k hk]; have := mu_le dt k; linarith
    have hμspos : 0 < ⨅ k, ds k := by linarith
    have hscut' : ds i ≤ 2 * ⨅ k, ds k := by rw [hdsi]; linarith
    have htcut' : dt i ≤ 2 * ⨅ k, dt k := by rw [hdti]; exact htcut
    -- the eligible sets grow
    have hsub : Finset.univ.filter (fun k => ds k ≤ 2 * ⨅ k', ds k') ⊆
        Finset.univ.filter (fun k => dt k ≤ 2 * ⨅ k', dt k') := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki; exact htcut'
      · rw [← hother k hki]; linarith
    set Fs := Finset.univ.filter (fun k => ds k ≤ 2 * ⨅ k', ds k')
    set Ft := Finset.univ.filter (fun k => dt k ≤ 2 * ⨅ k', dt k')
    have hiFs : i ∈ Fs := by simp [Fs, hscut']
    have hiFt : i ∈ Ft := hsub hiFs
    have hDs : 0 < ∑ k ∈ Fs, (ds k)⁻¹ ^ 2 :=
      lt_of_lt_of_le (by rw [hdsi]; exact pow_pos (inv_pos.mpr hspos) 2)
        (Finset.single_le_sum (f := fun k => (ds k)⁻¹ ^ 2) (fun k _ => by positivity) hiFs)
    have hDt : 0 < ∑ k ∈ Ft, (dt k)⁻¹ ^ 2 :=
      lt_of_lt_of_le (by rw [hdti]; exact pow_pos (inv_pos.mpr (by linarith)) 2)
        (Finset.single_le_sum (f := fun k => (dt k)⁻¹ ^ 2) (fun k _ => by positivity) hiFt)
    have hinv : t⁻¹ ^ 2 ≤ s⁻¹ ^ 2 := by
      have : t⁻¹ ≤ s⁻¹ := inv_anti₀ hspos hst
      exact pow_le_pow_left₀ (by positivity) this 2
    have key : t⁻¹ ^ 2 * ∑ k ∈ Fs, (ds k)⁻¹ ^ 2 ≤ s⁻¹ ^ 2 * ∑ k ∈ Ft, (dt k)⁻¹ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ k ∈ Fs, t⁻¹ ^ 2 * (ds k)⁻¹ ^ 2 ≤ ∑ k ∈ Fs, s⁻¹ ^ 2 * (dt k)⁻¹ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hki : k = i
            · subst hki; rw [hdsi, hdti]; rw [mul_comm]
            · rw [hother k hki]
              exact mul_le_mul_of_nonneg_right hinv (by positivity)
        _ ≤ ∑ k ∈ Ft, s⁻¹ ^ 2 * (dt k)⁻¹ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
    have es : bsCol ds i = s⁻¹ ^ 2 / ∑ k ∈ Fs, (ds k)⁻¹ ^ 2 := by
      unfold bsCol; rw [if_neg hμspos.ne', if_pos hscut', hdsi]
    have et : bsCol dt i = t⁻¹ ^ 2 / ∑ k ∈ Ft, (dt k)⁻¹ ^ 2 := by
      unfold bsCol; rw [if_neg hμt, if_pos htcut', hdti]
    rw [es, et, div_le_div_iff₀ hDt hDs]
    linarith [key]


lemma bs_integrable [Nonempty (Fin n)] {c : Fin n → ℝ} (hc : ∀ a, 0 ≤ c a) (i j : Fin n)
    (hji : j ≠ i) :
    MeasureTheory.IntegrableOn (fun u => bsCol (Function.update c i u) i) (Set.Ioi 0) := by
  set R := 2 * c j
  have hR : 0 ≤ R := by have := hc j; positivity
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · refine MeasureTheory.IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    exact (bs_antitone hc i).mono (fun x hx => hx.1)
      |>.integrableOn_isCompact isCompact_Icc
  · refine (MeasureTheory.integrableOn_zero).congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : R < u := hu
    exact (bs_cutoff i j hji (by linarith) hu').symm

end TIESharpWork

theorem solution (n : ℕ) (hn : 2 ≤ n)
    (c : Fin n → ℝ) (hc : ∀ a, 0 ≤ c a) (i : Fin n) :
    0 ≤ TIESharp.bsCol c i ∧ (∑ k, TIESharp.bsCol c k) = 1 ∧
    AntitoneOn (fun s => TIESharp.bsCol (Function.update c i s) i) (Set.Ici 0) ∧
    MeasureTheory.IntegrableOn (fun u => TIESharp.bsCol (Function.update c i u) i) (Set.Ioi 0) ∧
    ∀ s : ℝ, 0 ≤ s →
      MeasureTheory.IntegrableOn (fun u => TIESharp.bsCol (Function.update c i u) i) (Set.Ioi s) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- a machine different from `i`
  obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  have hint := TIESharpWork.bs_integrable hc i j hji
  refine ⟨TIESharpWork.bs_nonneg c i, TIESharpWork.bs_sum hc, TIESharpWork.bs_antitone hc i,
    hint, fun s hs => hint.mono_set fun x hx => ?_⟩
  exact lt_of_le_of_lt hs hx
