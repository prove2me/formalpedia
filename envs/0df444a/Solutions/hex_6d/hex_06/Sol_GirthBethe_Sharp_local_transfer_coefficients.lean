-- Prove2me | solution 1 for GirthBethe.Sharp.local_transfer_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:27:10.415901+00:00
-- url     : https://prove2.me/submissions/8bdc8c74-a92c-4b63-a1b5-c889a134e788

import Mathlib
import Definitions.hex_bd.hex_4c.Def_GirthBethe_Sharp_FlowNetwork

open Finset

namespace GBx_FLOW43

variable {ι : Type*} [DecidableEq ι]

lemma lo_bound (Q : Finset ι) (a b : ι → ℝ) (D ak : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hak : 0 ≤ ak) (hQa : ∑ j ∈ Q, a j ≤ D) (hQb : ∑ j ∈ Q, b j ≤ D + ak)
    (hsingle : ∀ j ∈ Q, a j + b j ≤ D + ak) :
    ∑ j ∈ Q, max 0 (a j + b j - D) ≤ ak := by
  set P := Q.filter (fun j => 0 < a j + b j - D) with hP
  have hsum : ∑ j ∈ Q, max 0 (a j + b j - D) = ∑ j ∈ P, (a j + b j - D) := by
    rw [hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact max_eq_right h.le
    · exact max_eq_left (not_lt.mp h)
  rw [hsum]
  have hPQ : P ⊆ Q := Finset.filter_subset _ _
  rcases Nat.lt_or_ge P.card 2 with hc | hc
  · interval_cases h : P.card
    · rw [Finset.card_eq_zero.mp h]; simpa using hak
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
      rw [hj, Finset.sum_singleton]
      have := hsingle j (hPQ (by rw [hj]; exact Finset.mem_singleton_self j)); linarith
  · have h1 : ∑ j ∈ P, a j ≤ D := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hPQ
      (fun i _ _ => ha i)) hQa
    have h2 : ∑ j ∈ P, b j ≤ D + ak := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hPQ
      (fun i _ _ => hb i)) hQb
    have hD : 0 ≤ D := le_trans (Finset.sum_nonneg fun i _ => ha i) hQa
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have : (2 : ℝ) ≤ P.card := by exact_mod_cast hc
    nlinarith

/-- general transport lemma, induction on the set of rows. -/
lemma transport (C : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (R : Finset ι) :
    R ⊆ C → ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) → ∑ i ∈ R, a i ≤ ∑ j ∈ C, b j →
      (∀ k ∈ R, a k ≤ ∑ j ∈ C.erase k, b j) →
      ∃ α : ι → ι → ℝ, (∀ i j, 0 ≤ α i j) ∧ (∀ i, α i i = 0) ∧
        (∀ i ∈ R, ∑ j ∈ C, α i j = a i) ∧ (∀ j ∈ C, ∑ i ∈ R, α i j ≤ b j) := by
  induction R using Finset.induction_on with
  | empty =>
    intro _ b hb _ _
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => rfl, by simp, fun j _ => by simpa using hb j⟩
  | insert k R0 hk ih =>
    intro hRC b hb hsum hrow
    have hkC : k ∈ C := hRC (Finset.mem_insert_self k R0)
    have hR0C : R0 ⊆ C := fun x hx => hRC (Finset.mem_insert_of_mem hx)
    set B := ∑ j ∈ C, b j with hB
    have hsumk : a k + ∑ i ∈ R0, a i ≤ B := by rwa [Finset.sum_insert hk] at hsum
    have hR0nn : 0 ≤ ∑ i ∈ R0, a i := Finset.sum_nonneg fun i _ => ha i
    have hBk : ∑ j ∈ C.erase k, b j = B - b k := by
      rw [hB, ← Finset.add_sum_erase C b hkC]; ring
    have hakB : a k ≤ ∑ j ∈ C.erase k, b j := hrow k (Finset.mem_insert_self k R0)
    -- lower bounds
    let lo : ι → ℝ := fun j => if j ∈ R0 then max 0 (a j + a k + b j - B) else 0
    have hlo_nn : ∀ j, 0 ≤ lo j := fun j => by
      simp only [lo]; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hj_row : ∀ j ∈ R0, a j + b j ≤ B := fun j hj => by
      have := hrow j (Finset.mem_insert_of_mem hj)
      have hjC := hR0C hj
      rw [show ∑ x ∈ C.erase j, b x = B - b j by rw [hB, ← Finset.add_sum_erase C b hjC]; ring]
        at this
      linarith
    have hlo_le : ∀ j, lo j ≤ b j := fun j => by
      simp only [lo]; split_ifs with hj
      · refine max_le (hb j) ?_
        have : a j ≤ ∑ i ∈ R0, a i := Finset.single_le_sum (fun i _ => ha i) hj
        linarith [ha j]
      · exact hb j
    have hR0sub : R0 ⊆ C.erase k := fun x hx => Finset.mem_erase.mpr
      ⟨fun h => hk (h ▸ hx), hR0C hx⟩
    have hlo_sum : ∑ j ∈ C.erase k, lo j = ∑ j ∈ R0, max 0 (a j + b j - (B - a k)) := by
      rw [← Finset.sum_subset hR0sub (fun j _ hj => by simp [lo, hj])]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [lo, if_pos hj]; congr 1; ring
    have hlo_ak : ∑ j ∈ C.erase k, lo j ≤ a k := by
      rw [hlo_sum]
      refine lo_bound R0 a b (B - a k) (a k) ha hb (ha k) (by linarith) ?_ ?_
      · have : ∑ j ∈ R0, b j ≤ B := Finset.sum_le_sum_of_subset_of_nonneg hR0C
          (fun i _ _ => hb i)
        linarith
      · intro j hj; linarith [hj_row j hj]
    set SL := ∑ j ∈ C.erase k, lo j with hSL
    set SB := ∑ j ∈ C.erase k, b j with hSB
    set θ : ℝ := (a k - SL) / (SB - SL) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    let t : ι → ℝ := fun j => if j ∈ C.erase k then lo j + θ * (b j - lo j) else 0
    have ht_nn : ∀ j, 0 ≤ t j := fun j => by
      simp only [t]; split_ifs
      · nlinarith [hlo_nn j, hlo_le j]
      · exact le_rfl
    have ht_le : ∀ j, t j ≤ b j := fun j => by
      simp only [t]; split_ifs
      · nlinarith [hlo_nn j, hlo_le j]
      · exact hb j
    have ht_lo : ∀ j ∈ C.erase k, lo j ≤ t j := fun j hj => by
      simp only [t, if_pos hj]; nlinarith [hlo_le j]
    have ht_k : t k = 0 := by simp [t]
    have ht_sum : ∑ j ∈ C, t j = a k := by
      rw [← Finset.add_sum_erase C t hkC, ht_k, zero_add]
      rw [Finset.sum_congr rfl (fun j hj => (if_pos hj : t j = _))]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [← hSL, ← hSB]
      rcases eq_or_ne (SB - SL) 0 with h0 | h0
      · have : θ = 0 := by rw [hθ, h0, div_zero]
        rw [this]; linarith
      · rw [hθ, div_mul_cancel₀ _ h0]; ring
    -- recursive call
    obtain ⟨α0, hα0nn, hα0d, hα0r, hα0c⟩ := ih hR0C (fun j => b j - t j)
      (fun j => by linarith [ht_le j])
      (by rw [Finset.sum_sub_distrib, ht_sum]; linarith)
      (by
        intro j hj
        have hjC := hR0C hj
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        have hjCk : j ∈ C.erase k := Finset.mem_erase.mpr ⟨hjk, hjC⟩
        rw [Finset.sum_sub_distrib]
        have e1 : ∑ x ∈ C.erase j, b x = B - b j := by
          rw [hB, ← Finset.add_sum_erase C b hjC]; ring
        have e2 : ∑ x ∈ C.erase j, t x = a k - t j := by
          rw [← ht_sum, ← Finset.add_sum_erase C t hjC]; ring
        rw [e1, e2]
        have h1 := ht_lo j hjCk
        have h2 : a j + a k + b j - B ≤ lo j := by simp only [lo, if_pos hj]; exact le_max_right _ _
        linarith)
    refine ⟨fun i j => if i = k then t j else α0 i j, ?_, ?_, ?_, ?_⟩
    · intro i j; dsimp only; split_ifs
      · exact ht_nn j
      · exact hα0nn i j
    · intro i; dsimp only; split_ifs with h
      · rw [h, ht_k]
      · exact hα0d i
    · intro i hi; dsimp only
      rcases Finset.mem_insert.mp hi with h | h
      · simp only [h, if_true]; exact ht_sum
      · have hik : i ≠ k := fun e => hk (e ▸ h)
        simp only [hik, if_false]; exact hα0r i h
    · intro j hj
      rw [Finset.sum_insert hk]
      simp only [if_true]
      have : ∑ i ∈ R0, (if i = k then t j else α0 i j) = ∑ i ∈ R0, α0 i j :=
        Finset.sum_congr rfl fun i hi => if_neg (fun (e : i = k) => hk (e ▸ hi))
      rw [this]
      have := hα0c j hj
      linarith

open GirthBethe.Sharp in
open scoped Classical in
theorem main43 {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (Jp Jm : Edge E → ℝ)
    (hp : ∀ e, 0 ≤ Jp e) (hm : ∀ e, 0 ≤ Jm e) (v : L ⊕ R)
    (htotal : vertexWeight Jm v ≤ vertexWeight Jp v)
    (hoff : ∀ e : Edge E, Inc v e.1 →
      Jm e ≤ ∑ f with Inc v f.1 ∧ f ≠ e, Jp f) :
    ∃ α : Edge E → Edge E → ℝ, SatisfiesCoeffCond Jp Jm v α := by
  set S : Finset (Edge E) := Finset.univ.filter (fun e => Inc v e.1) with hS
  have hvw : ∀ J : Edge E → ℝ, vertexWeight J v = ∑ e ∈ S, J e := fun J => by
    unfold vertexWeight
    exact (Finset.sum_subtype _ (fun e => by simp [hS]) J).symm
  have hfilt : ∀ e : Edge E, (Finset.univ.filter (fun f : Edge E => Inc v f.1 ∧ f ≠ e)) =
      S.erase e := fun e => by
    ext f; simp [hS, and_comm]
  obtain ⟨α, hnn, hd, hr, hc⟩ := transport S Jm hm S subset_rfl Jp hp
    (by rw [← hvw, ← hvw]; exact htotal)
    (fun k hk => by
      have hk' : Inc v k.1 := (Finset.mem_filter.mp hk).2
      have := hoff k hk'; rwa [hfilt] at this)
  refine ⟨α, fun e f _ _ _ => hnn e f, fun e he => ?_, fun f hf => ?_⟩
  · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    rw [hfilt, ← hr e heS, ← Finset.add_sum_erase S _ heS, hd, zero_add]
  · have hfS : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    have h1 : (Finset.univ.filter (fun e : Edge E => Inc v e.1 ∧ e ≠ f)) = S.erase f := hfilt f
    rw [h1]
    have := hc f hfS
    rw [← Finset.add_sum_erase S _ hfS, hd, zero_add] at this
    exact this

end GBx_FLOW43

open GirthBethe.Sharp in
open scoped Classical in
theorem solution {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (Jp Jm : Edge E → ℝ)
    (hp : ∀ e, 0 ≤ Jp e) (hm : ∀ e, 0 ≤ Jm e) (v : L ⊕ R)
    (htotal : vertexWeight Jm v ≤ vertexWeight Jp v)
    (hoff : ∀ e : Edge E, Inc v e.1 →
      Jm e ≤ ∑ f with Inc v f.1 ∧ f ≠ e, Jp f) :
    ∃ α : Edge E → Edge E → ℝ, SatisfiesCoeffCond Jp Jm v α :=
  GBx_FLOW43.main43 E Jp Jm hp hm v htotal hoff

