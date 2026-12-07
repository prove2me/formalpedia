-- Prove2me | solution 1 for LosslessQLTC.eq_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:18:10.657574+00:00
-- url     : https://prove2.me/submissions/e322d47f-1bc0-4f46-8770-72c755a4756f

import Mathlib
import Definitions.hex_6c.hex_14.Def_LosslessQLTC_normC

open LosslessQLTC

private lemma sum_level_eq {k s : ℕ} (X : SquareComplex k) (P : X.Vtx → Prop) [DecidablePred P]
    (g : X.Vtx → ℝ) (hP : ∀ x, P x → (X.type x).card = s) :
    (∑ w : Level X s, if P w.1 then g w.1 else 0) = ∑ x ∈ Finset.univ.filter P, g x := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun w _ => w.1) (fun w hw => by simpa using hw)
    (fun a _ b _ h => Subtype.ext h) (fun x hx => ?_) (fun _ _ => rfl)
  have hx' : P x := by simpa using hx
  exact ⟨⟨x, hP x hx'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'⟩, rfl⟩

private lemma up_card {k s : ℕ} (X : SquareComplex k) (v : Level X s) (x : X.Vtx)
    (h : X.up v.1 x) : (X.type x).card = s + 1 := by
  obtain ⟨i, hi, hx⟩ := X.up_type h
  rw [hx, Finset.card_insert_of_notMem hi, v.2]

theorem solution {k s : ℕ} (X : SquareComplex k) (hs : s < k) (v : Level X s) :
    (∀ i, i ∉ X.type v.1 →
      (∑ w : Level X (s + 1),
          if X.up v.1 w.1 ∧ X.type w.1 = insert i (X.type v.1) then weight X w.1 else 0) =
        (X.D i : ℝ) / (prodD X.D (insert i (X.type v.1)) : ℝ) ∧
      (X.D i : ℝ) / (prodD X.D (insert i (X.type v.1)) : ℝ) = weight X v.1) ∧
    normC X (delta X s (Pi.single v 1)) =
      (∑ w : Level X (s + 1), if X.up v.1 w.1 then weight X w.1 else 0) ∧
    (∑ w : Level X (s + 1), if X.up v.1 w.1 then weight X w.1 else 0) =
      ∑ i ∈ Finset.univ \ X.type v.1,
        (X.D i : ℝ) / (prodD X.D (insert i (X.type v.1)) : ℝ) ∧
    (∑ i ∈ Finset.univ \ X.type v.1,
        (X.D i : ℝ) / (prodD X.D (insert i (X.type v.1)) : ℝ)) =
      ((k : ℝ) - s) * weight X v.1 := by
  set I := X.type v.1 with hI
  have hdir : ∀ i, i ∉ I →
      (∑ x ∈ Finset.univ.filter fun x => X.up v.1 x ∧ X.type x = insert i I, weight X x) =
        (X.D i : ℝ) / (prodD X.D (insert i I) : ℝ) := by
    intro i hi
    rw [Finset.sum_congr rfl fun x hx => by
      rw [weight, (Finset.mem_filter.1 hx).2.2], Finset.sum_const, X.deg_up _ _ hi,
      nsmul_eq_mul]
    ring
  have hw : ∀ i, i ∉ I → (X.D i : ℝ) / (prodD X.D (insert i I) : ℝ) = weight X v.1 := by
    intro i hi
    have := X.D_pos i
    rw [weight, ← hI, prodD, Finset.prod_insert hi, Nat.cast_mul, ← prodD]
    field_simp
  refine ⟨fun i hi => ⟨?_, hw i hi⟩, ?_, ?_, ?_⟩
  · exact (sum_level_eq X _ _ fun x hx => up_card X v x hx.1).trans (hdir i hi)
  · unfold normC
    refine Finset.sum_congr rfl fun w _ => ?_
    have : delta X s (Pi.single v 1) w = if X.up v.1 w.1 then 1 else 0 := by
      simp only [delta, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [this]
    split_ifs <;> simp_all
  · refine (sum_level_eq X _ _ (up_card X v)).trans ?_
    rw [← Finset.sum_congr rfl fun i hi =>
      hdir i (Finset.mem_sdiff.1 hi).2]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_sdiff]
      constructor
      · intro h
        obtain ⟨i, hi, hx⟩ := X.up_type h
        exact ⟨i, hi, h, hx⟩
      · rintro ⟨i, _, h, _⟩
        exact h
    · intro i hi j hj hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter] at hx hx'
      have hmem : i ∈ insert j I := by rw [← hx'.2.2, hx.2.2]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hmem with h | h
      · exact hij h
      · exact (Finset.mem_sdiff.1 hi).2 h
  · rw [Finset.sum_congr rfl fun i hi => hw i (Finset.mem_sdiff.1 hi).2, Finset.sum_const,
      nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, v.2, Nat.cast_sub hs.le]
