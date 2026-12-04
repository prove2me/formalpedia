-- Prove2me | solution 1 for CNFLearnMQ.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T06:06:47.534953+00:00
-- url     : https://prove2.me/submissions/03bbf2ad-f9af-41db-a2c0-6371ac2d8c9e

import Mathlib
import Definitions.hex_15.hex_6c.Def_CNFLearnMQ_cores

set_option autoImplicit false

namespace CNFAux
open CNFLearnMQ CNFLearning873.Valiant

lemma core_sub {n : ℕ} (Φ : CNF n) (X : Assignment n) (R : Finset (Fin n)) (hR : IsCore Φ X R)
    (c : Clause n) (hc : c ∈ Φ) (hv : ¬ Sat (flipOn X R) c) : R ⊆ support c := by
  classical
  intro v hvR
  by_contra hvs
  apply hv
  obtain ⟨i, hi⟩ := hR.2 (R.erase v) (Finset.erase_ssubset hvR) c hc
  show ∃ i, c i = some (flipOn X R i)
  refine ⟨i, ?_⟩
  have hiv : i ≠ v := by
    rintro rfl
    apply hvs
    show i ∈ Finset.univ.filter (fun j => (c j).isSome)
    simp [hi]
  rw [hi]
  unfold flipOn
  simp [Finset.mem_erase, hiv]

lemma core_inj {n : ℕ} (Φ : CNF n) (X : Assignment n) (R R' : Finset (Fin n))
    (hR : IsCore Φ X R) (hR' : IsCore Φ X R') (c : Clause n) (hc : c ∈ Φ)
    (hv : ¬ Sat (flipOn X R) c) (hv' : ¬ Sat (flipOn X R') c) : R = R' := by
  classical
  have h1 := core_sub Φ X R hR c hc hv
  have h2 := core_sub Φ X R' hR' c hc hv'
  ext v
  by_cases hvs : v ∈ support c
  · have hsome : (c v).isSome := by
      have : v ∈ Finset.univ.filter (fun j => (c j).isSome) := hvs
      simpa using this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    have e1 : flipOn X R v ≠ b := fun h =>
      hv (Exists.intro v (by rw [hb, h]) : ∃ i, c i = some (flipOn X R i))
    have e2 : flipOn X R' v ≠ b := fun h =>
      hv' (Exists.intro v (by rw [hb, h]) : ∃ i, c i = some (flipOn X R' i))
    have e3 : flipOn X R v = flipOn X R' v := by
      cases hA : flipOn X R v <;> cases hB : flipOn X R' v <;> cases b <;> simp_all
    unfold flipOn at e3
    by_cases a : v ∈ R <;> by_cases a' : v ∈ R' <;> simp [a, a'] at e3 ⊢
  · exact ⟨fun h => absurd (h1 h) hvs, fun h => absurd (h2 h) hvs⟩

end CNFAux

open CNFLearnMQ

open CNFLearning873.Valiant

theorem solution {n k d : ℕ} (Φ : CNF n) (hm : 1 ≤ Φ.card)
    (hw : ∀ c ∈ Φ, 1 ≤ width c ∧ width c ≤ k) (hdeg : DegreeBound Φ d)
    (X : Assignment n) (hX : X ∈ solutions Φ) :
    (∀ R₁ ∈ cores Φ X, ∀ R₂ ∈ cores Φ X, R₁ ⊆ R₂ → R₁ = R₂) ∧
    ((cores Φ X).card ≤ Φ.card ∧ Φ.card ≤ n * d ∧
      (∀ R ∈ cores Φ X, 1 ≤ R.card ∧ R.card ≤ k) ∧
      ((∀ c ∈ Φ, width c = k) → (Φ.card : ℝ) ≤ (n : ℝ) * d / k)) ∧
    (∀ R ∈ cores Φ X, ((cores Φ X).filter fun R' => (R' ∩ R).Nonempty).card ≤ d * k) := by
  classical
  have hmem : ∀ R, R ∈ cores Φ X ↔ IsCore Φ X R := by
    intro R
    unfold cores
    simp
  have hXsat : SatAll Φ X := by
    unfold solutions at hX
    exact (Finset.mem_filter.mp hX).2
  have hex : ∀ R ∈ cores Φ X, ∃ c ∈ Φ, ¬ Sat (flipOn X R) c := by
    intro R hR
    have h := ((hmem R).mp hR).1
    unfold SatAll at h
    push_neg at h
    exact h
  choose! f hf using hex
  have hsub : ∀ R ∈ cores Φ X, R ⊆ support (f R) := fun R hR =>
    CNFAux.core_sub Φ X R ((hmem R).mp hR) (f R) (hf R hR).1 (hf R hR).2
  have hinj : ∀ R ∈ cores Φ X, ∀ R' ∈ cores Φ X, f R = f R' → R = R' := fun R hR R' hR' e =>
    CNFAux.core_inj Φ X R R' ((hmem R).mp hR) ((hmem R').mp hR') (f R) (hf R hR).1 (hf R hR).2
      (by rw [e]; exact (hf R' hR').2)
  have hW : ∑ c ∈ Φ, width c ≤ n * d := by
    have h1 : ∀ c : Clause n, width c = ∑ v : Fin n, if v ∈ support c then 1 else 0 := by
      intro c
      rw [← Finset.card_filter]
      show (support c).card = _
      congr 1
      ext v
      simp
    rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
    calc ∑ v : Fin n, ∑ c ∈ Φ, (if v ∈ support c then 1 else 0)
        = ∑ v : Fin n, (Φ.filter fun c => v ∈ support c).card := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.card_filter]
      _ ≤ ∑ _v : Fin n, d := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = n * d := by simp
  have hcard : ∀ R ∈ cores Φ X, R.card ≤ k := fun R hR =>
    le_trans (Finset.card_le_card (hsub R hR)) (hw _ (hf R hR).1).2
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro R₁ h1 R₂ h2 hs
    by_contra hne
    exact ((hmem R₁).mp h1).1
      (((hmem R₂).mp h2).2 R₁ (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩))
  · apply Finset.card_le_card_of_injOn f
    · intro R hR
      simp only [Finset.mem_coe] at hR ⊢
      exact (hf R hR).1
    · intro R hR R' hR' e
      simp only [Finset.mem_coe] at hR hR'
      exact hinj R hR R' hR' e
  · calc Φ.card = ∑ _c ∈ Φ, 1 := by simp
      _ ≤ ∑ c ∈ Φ, width c := Finset.sum_le_sum (fun c hc => (hw c hc).1)
      _ ≤ n * d := hW
  · intro R hR
    constructor
    · apply Finset.card_pos.mpr
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      apply ((hmem ∅).mp hR).1
      have : flipOn X ∅ = X := by
        funext v
        simp [flipOn]
      rw [this]
      exact hXsat
    · exact hcard R hR
  · intro hk
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hm
    have hk1 : 1 ≤ k := by
      have := (hw c0 hc0).1
      rw [hk c0 hc0] at this
      exact this
    have hsum : Φ.card * k ≤ n * d := by
      calc Φ.card * k = ∑ c ∈ Φ, width c := by
            rw [Finset.sum_congr rfl hk, Finset.sum_const, smul_eq_mul]
        _ ≤ n * d := hW
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [le_div_iff₀ hkr]
    exact_mod_cast hsum
  · intro R hR
    calc ((cores Φ X).filter fun R' => (R' ∩ R).Nonempty).card
        ≤ (R.biUnion (fun v => Φ.filter fun c => v ∈ support c)).card := by
          apply Finset.card_le_card_of_injOn f
          · intro R' hR'
            simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
              at hR'
            simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter]
            obtain ⟨v, hv⟩ := hR'.2
            exact ⟨v, (Finset.mem_inter.mp hv).2, (hf R' hR'.1).1,
              hsub R' hR'.1 (Finset.mem_inter.mp hv).1⟩
          · intro R₁ h1 R₂ h2 e
            simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
              at h1 h2
            exact hinj R₁ h1.1 R₂ h2.1 e
      _ ≤ ∑ v ∈ R, (Φ.filter fun c => v ∈ support c).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ R, d := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = R.card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d * k := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left d (hcard R hR)
