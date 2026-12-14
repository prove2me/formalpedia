-- Prove2me | solution 1 for Prove2MeAlmironMoyanoWilfThreshold.uniform_at_generator_count
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:34:41.702993+00:00
-- url     : https://prove2.me/submissions/6d1c387f-d03c-46d6-8cab-be158da5bce4

import Definitions.hex_84.hex_70.Def_Prove2MeAlmironMoyanoWilfThreshold

open Prove2MeAlmironMoyanoWilfThreshold

open scoped BigOperators

namespace P2M_7e4e0461

lemma conductor_eq (D : Set ℕ) (c : ℕ) (hc : Tail D c) (hmin : ∀ c' < c, ¬ Tail D c') :
    conductor D = c := by
  unfold Prove2MeAlmironMoyanoWilfThreshold.conductor
  apply le_antisymm (Nat.sInf_le hc)
  refine le_csInf ⟨c, hc⟩ ?_
  intro c' hc'
  by_contra h
  exact hmin c' (not_le.mp h) hc'

lemma ncard_multiples (m q : ℕ) (hm : 0 < m) :
    Set.ncard {n | n < m * q ∧ m ∣ n} = q := by
  have : {n | n < m * q ∧ m ∣ n} = ((Finset.range q).image (fun j => m * j) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨hn, j, rfl⟩
      exact ⟨j, (Nat.mul_lt_mul_left hm).mp hn, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hm).mpr hj, dvd_mul_right m j⟩
  rw [this, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hm h),
    Finset.card_range]

lemma part1 (m : ℕ) (hm : 0 < m) (S D : Set ℕ) (hS : Prove2MeAlmironMoyanoWilfThreshold.Semigroup S) (hmul : multiplicity S = m)
    (hD : ModuleFor S D) : 0 ≤ wilfValue D m := by
  obtain ⟨h0, hadd, c, hc⟩ := hS
  have hne : {x | 0 < x ∧ x ∈ S}.Nonempty :=
    ⟨c + 1, Nat.succ_pos c, hc (c + 1) (Nat.le_succ c)⟩
  have hmS : m ∈ S := by
    have := Nat.sInf_mem hne
    unfold Prove2MeAlmironMoyanoWilfThreshold.multiplicity at hmul
    rw [hmul] at this
    exact this.2
  have hmulS : ∀ i, i * m ∈ S := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      rw [add_mul, one_mul]
      exact hadd _ ih _ hmS
  have hmulD : ∀ i, i * m ∈ D := fun i => by simpa using hD.2 0 hD.1 (i * m) (hmulS i)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = conductor D := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c₀ + m - 1) / m := ⟨_, rfl⟩
  have hsub : ((Finset.range q).image (fun i => i * m) : Set ℕ) ⊆ D ∩ Set.Iio c₀ := by
    intro n hn
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    refine ⟨hmulD i, ?_⟩
    have h1 : (i + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
    have h2 : q * m ≤ c₀ + m - 1 := by rw [hq]; exact Nat.div_mul_le_self _ _
    rw [add_mul, one_mul] at h1
    simp only [Set.mem_Iio]
    omega
  have hcard : q ≤ leftCount D := by
    unfold leftCount
    rw [← hc₀]
    calc q = ((Finset.range q).image (fun i => i * m)).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hm h),
            Finset.card_range]
      _ = Set.ncard ((Finset.range q).image (fun i => i * m) : Set ℕ) :=
          (Set.ncard_coe_finset _).symm
      _ ≤ Set.ncard (D ∩ Set.Iio c₀) :=
          Set.ncard_le_ncard hsub ((Set.finite_Iio c₀).subset Set.inter_subset_right)
  have hmq : c₀ ≤ m * q := by
    have h1 : m * q + (c₀ + m - 1) % m = c₀ + m - 1 := by rw [hq]; exact Nat.div_add_mod _ _
    have h2 := Nat.mod_lt (c₀ + m - 1) hm
    omega
  have hfin : c₀ ≤ m * leftCount D := le_trans hmq (Nat.mul_le_mul_left m hcard)
  unfold wilfValue
  rw [← hc₀]
  have : (c₀ : ℤ) ≤ (m : ℤ) * (leftCount D : ℤ) := by exact_mod_cast hfin
  linarith

lemma part2 (m r k : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (hk : k < m) :
    ∃ S D : Set ℕ, Prove2MeAlmironMoyanoWilfThreshold.Semigroup S ∧ multiplicity S = m ∧ ModuleFor S D ∧ generators S D = r ∧
      wilfValue D k < 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = m * m := ⟨_, rfl⟩
  have hM2 : 2 * m ≤ M := by rw [hM]; exact Nat.mul_le_mul_right m hm
  have hmM : m ∣ M := hM ▸ dvd_mul_right m m
  have hMm : m * (m - 1) = M - m := by rw [hM]; exact Nat.mul_sub_one m m
  obtain ⟨a, ha⟩ : ∃ a, a = M - r + 1 := ⟨_, rfl⟩
  refine ⟨{n | m ∣ n ∨ M ≤ n}, {n | m ∣ n ∨ a ≤ n}, ?_, ?_, ?_, ?_, ?_⟩
  · -- Semigroup
    refine ⟨Or.inl (dvd_zero m), ?_, M, fun n hn => Or.inr hn⟩
    rintro x (hx | hx) y (hy | hy)
    · exact Or.inl (dvd_add hx hy)
    · right; omega
    · right; omega
    · right; omega
  · -- multiplicity
    unfold Prove2MeAlmironMoyanoWilfThreshold.multiplicity
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, Or.inl (dvd_refl m)⟩
    · refine le_csInf ⟨m, by omega, Or.inl (dvd_refl m)⟩ ?_
      rintro x ⟨hx0, hx | hx⟩
      · exact Nat.le_of_dvd hx0 hx
      · omega
  · -- ModuleFor
    refine ⟨Or.inl (dvd_zero m), ?_⟩
    rintro d (hd | hd) s (hs | hs)
    · exact Or.inl (dvd_add hd hs)
    · right; omega
    · right; omega
    · right; omega
  · -- generators
    unfold generators
    have hset : {d | d ∈ {n | m ∣ n ∨ a ≤ n} ∧
        ¬ ∃ e ∈ {n | m ∣ n ∨ a ≤ n}, e < d ∧ d - e ∈ {n | m ∣ n ∨ M ≤ n}} =
        insert 0 (Set.Ico a M) := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_Ico]
      constructor
      · rintro ⟨hd, hng⟩
        by_contra hcon
        push Not at hcon
        apply hng
        refine ⟨0, Or.inl (dvd_zero m), by omega, ?_⟩
        rw [Nat.sub_zero]
        rcases hd with hd | hd
        · exact Or.inl hd
        · exact Or.inr (hcon.2 hd)
      · rintro (rfl | ⟨had, hdM⟩)
        · refine ⟨Or.inl (dvd_zero m), ?_⟩
          rintro ⟨e, _, he, _⟩
          omega
        · have hnd : ¬ m ∣ d := by
            rintro ⟨j, rfl⟩
            have h1 : j < m := by
              rw [hM] at hdM
              exact (Nat.mul_lt_mul_left (by omega)).mp hdM
            have h2 : m * j ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
            omega
          refine ⟨Or.inr had, ?_⟩
          rintro ⟨e, he, hed, hdiff⟩
          rcases hdiff with hdiff | hdiff
          · rcases he with he | he
            · apply hnd
              have := dvd_add hdiff he
              rwa [Nat.sub_add_cancel hed.le] at this
            · have := Nat.le_of_dvd (by omega) hdiff
              omega
          · omega
    rw [hset, Set.ncard_insert_of_notMem (by simp only [Set.mem_Ico]; omega),
      Set.ncard_Ico_nat]
    omega
  · -- wilfValue < 0
    rcases Nat.lt_or_ge r m with hrm' | hrm'
    · -- r < m: conductor = a
      have hc : conductor {n | m ∣ n ∨ a ≤ n} = a := by
        apply conductor_eq
        · intro n hn; exact Or.inr hn
        · intro c' hc' ht
          rcases ht (a - 1) (by omega) with h | h
          · have h' : m ∣ M - r := by
              have : a - 1 = M - r := by omega
              rwa [this] at h
            have h2 : m ∣ M - (M - r) := Nat.dvd_sub hmM h'
            rw [Nat.sub_sub_self (by omega)] at h2
            have := Nat.le_of_dvd (by omega) h2
            omega
          · omega
      have hl : leftCount {n | m ∣ n ∨ a ≤ n} = m := by
        unfold leftCount
        rw [hc]
        have : {n | m ∣ n ∨ a ≤ n} ∩ Set.Iio a = {n | n < m * m ∧ m ∣ n} := by
          ext n
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
          constructor
          · rintro ⟨hn | hn, hna⟩
            · exact ⟨by rw [← hM]; omega, hn⟩
            · omega
          · rintro ⟨hn, hdn⟩
            refine ⟨Or.inl hdn, ?_⟩
            obtain ⟨j, rfl⟩ := hdn
            have h1 : j < m := (Nat.mul_lt_mul_left (by omega)).mp hn
            have h2 : m * j ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
            omega
        rw [this, ncard_multiples m m (by omega)]
      unfold wilfValue
      rw [hl, hc]
      have h1 : k * m ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (m - 1) * m = M - m := by rw [Nat.sub_one_mul, hM]
      have h3 : k * m < a := by omega
      have : (k : ℤ) * (m : ℤ) < (a : ℤ) := by exact_mod_cast h3
      linarith
    · -- r = m
      have hreq : r = m := le_antisymm hrm hrm'
      have hc : conductor {n | m ∣ n ∨ a ≤ n} = M - m := by
        apply conductor_eq
        · intro n hn
          rcases Nat.eq_or_lt_of_le hn with h | h
          · left; rw [← h, ← hMm]; exact dvd_mul_right m (m - 1)
          · right; omega
        · intro c' hc' ht
          rcases ht (M - m - 1) (by omega) with h | h
          · have hd1 : m ∣ M - m := by rw [← hMm]; exact dvd_mul_right m (m - 1)
            have h2 : m ∣ (M - m) - (M - m - 1) := Nat.dvd_sub hd1 h
            rw [show (M - m) - (M - m - 1) = 1 by omega] at h2
            have := Nat.le_of_dvd one_pos h2
            omega
          · omega
      have hl : leftCount {n | m ∣ n ∨ a ≤ n} = m - 1 := by
        unfold leftCount
        rw [hc]
        have : {n | m ∣ n ∨ a ≤ n} ∩ Set.Iio (M - m) = {n | n < m * (m - 1) ∧ m ∣ n} := by
          ext n
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
          rw [hMm]
          constructor
          · rintro ⟨hn | hn, hna⟩
            · exact ⟨hna, hn⟩
            · omega
          · rintro ⟨hn, hdn⟩
            exact ⟨Or.inl hdn, hn⟩
        rw [this, ncard_multiples m (m - 1) (by omega)]
      unfold wilfValue
      rw [hl, hc]
      have h1 : k * (m - 1) < m * (m - 1) := Nat.mul_lt_mul_of_pos_right hk (by omega)
      have h3 : k * (m - 1) < M - m := by omega
      have : (k : ℤ) * ((m - 1 : ℕ) : ℤ) < ((M - m : ℕ) : ℤ) := by exact_mod_cast h3
      linarith

end P2M_7e4e0461

open P2M_7e4e0461 in
theorem solution (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    IsLeast {k | 0 < k ∧ ∀ S D : Set ℕ, Prove2MeAlmironMoyanoWilfThreshold.Semigroup S → multiplicity S=m →
      ModuleFor S D → generators S D=r → 0 ≤ wilfValue D k} m := by
  refine ⟨⟨by omega, fun S D hS hmul hD _ => part1 m (by omega) S D hS hmul hD⟩, ?_⟩
  rintro k ⟨hk0, hk⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨S, D, hS, hmul, hD, hgen, hw⟩ := part2 m r k hm hr hrm hlt
  have := hk S D hS hmul hD hgen
  omega
