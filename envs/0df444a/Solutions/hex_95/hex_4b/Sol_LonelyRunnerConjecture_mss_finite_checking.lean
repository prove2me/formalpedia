-- Prove2me | solution 1 for LonelyRunnerConjecture.mss_finite_checking
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T08:41:56.410428+00:00
-- url     : https://prove2.me/submissions/798a7f02-698f-493d-b584-b6674e765e9d

import Mathlib
import Definitions.hex_fc.hex_55.Def_LonelyRunnerConjecture_Defs
open scoped BigOperators

open LonelyRunnerConjecture

private lemma two_mul_choose_succ_two (n : ℕ) :
    2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, Nat.mul_add, ih]
    ring

private lemma le_distToNearestInt_iff (x d : ℝ) :
    d ≤ distToNearestInt x ↔ ∀ z : ℤ, d ≤ |x - (z : ℝ)| := by
  unfold distToNearestInt
  rw [le_min_iff, Int.fract]
  constructor
  · rintro ⟨h1, h2⟩ z
    rcases le_or_gt z ⌊x⌋ with hz | hz
    · have hzr : (z : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hz
      have h3 : d ≤ x - (z : ℝ) := by linarith
      exact le_trans h3 (le_abs_self _)
    · have hz1 : ⌊x⌋ + 1 ≤ z := Int.add_one_le_iff.mpr hz
      have hzr : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz1
      have h3 : d ≤ (z : ℝ) - x := by linarith
      have h4 : (z : ℝ) - x ≤ |x - (z : ℝ)| := by
        rw [← abs_neg (x - (z : ℝ)), neg_sub]
        exact le_abs_self _
      exact le_trans h3 h4
  · intro h
    constructor
    · have h1 := h ⌊x⌋
      have hnn : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
      rwa [abs_of_nonneg hnn] at h1
    · have h2 := h (⌊x⌋ + 1)
      have hlt : x - ((⌊x⌋ : ℝ) + 1) ≤ 0 := by
        linarith [Int.lt_floor_add_one x]
      rw [Int.cast_add, Int.cast_one, abs_of_nonpos hlt] at h2
      linarith

private lemma distToNearestInt_of_approx (x y d ε : ℝ) (k : ℤ)
    (hy : d ≤ distToNearestInt y)
    (herr : |(x + (k : ℝ)) - y| ≤ ε) :
    d - ε ≤ distToNearestInt x := by
  rw [le_distToNearestInt_iff] at hy ⊢
  intro z
  have hz := hy (z + k)
  have htri : |y - ((z + k : ℤ) : ℝ)| ≤ |(x + (k : ℝ)) - y| + |x - (z : ℝ)| := by
    have heq : y - ((z + k : ℤ) : ℝ) = -((x + (k : ℝ)) - y) + (x - (z : ℝ)) := by
      push_cast
      ring
    rw [heq]
    exact le_trans (abs_add_le _ _) (by rw [abs_neg])
  linarith

private lemma lrc_of_le (k : ℕ) (hk : LRC k) {α : Type} [Fintype α]
    (w : α → ℕ) (hw_pos : ∀ a, 0 < w a)
    (hcard : (Finset.univ.image w).card ≤ k) :
    ∃ t : ℝ, ∀ a : α, (1 : ℝ) / (k + 1 : ℝ) ≤ distToNearestInt (t * (w a : ℝ)) := by
  classical
  let I : Finset ℕ := Finset.univ.image w
  let m : ℕ := I.sup id + 1
  let P : Finset ℕ := (Finset.range (k - I.card)).image (fun x => m + x)
  have hP_card : P.card = k - I.card := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.add_left_cancel hxy),
      Finset.card_range]
  have hdisj : Disjoint I P := by
    rw [Finset.disjoint_left]
    intro u huI huP
    rcases Finset.mem_image.mp huP with ⟨x, _, rfl⟩
    have hle : m + x ≤ I.sup id := Finset.le_sup (f := id) huI
    omega
  let S : Finset ℕ := I ∪ P
  have hS_card : S.card = k := by
    have hI_le : I.card ≤ k := hcard
    rw [Finset.card_union_of_disjoint hdisj, hP_card]
    omega
  have hS_pos : ∀ u ∈ S, 0 < u := by
    intro u hu
    rcases Finset.mem_union.mp hu with huI | huP
    · rcases Finset.mem_image.mp huI with ⟨a, _, rfl⟩
      exact hw_pos a
    · rcases Finset.mem_image.mp huP with ⟨x, _, rfl⟩
      omega
  rcases hk S hS_card hS_pos with ⟨t, ht⟩
  refine ⟨t, fun a => ht (w a) ?_⟩
  exact Finset.mem_union_left P (Finset.mem_image_of_mem w (Finset.mem_univ a))

private lemma finset_gcd_bezout {α : Type} [DecidableEq α] (S : Finset α) (v : α → ℕ) :
    ∃ c : α → ℤ, ∑ i ∈ S, c i * (v i : ℤ) = ((S.gcd v : ℕ) : ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | @insert a s ha ih =>
    rcases ih with ⟨c, hc⟩
    let A : ℤ := (v a).gcdA (s.gcd v)
    let B : ℤ := (v a).gcdB (s.gcd v)
    refine ⟨fun i => if i = a then A else B * c i, ?_⟩
    rw [Finset.sum_insert ha, Finset.gcd_insert]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ x ∈ s, (if x = a then A else B * c x) * (v x : ℤ) =
        B * ∑ x ∈ s, c x * (v x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rw [if_neg hxa, mul_assoc]
    rw [hsum, hc]
    have hab : (((v a).gcd (s.gcd v) : ℕ) : ℤ) = (v a : ℤ) * A + ((s.gcd v : ℕ) : ℤ) * B :=
      Nat.gcd_eq_gcd_ab (v a) (s.gcd v)
    have hgcd_eq : (gcd (v a) (s.gcd v) : ℕ) = (v a).gcd (s.gcd v) := rfl
    rw [hgcd_eq, hab]
    ring

private def NonemptyPowerset (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.erase ∅

private abbrev Idx (n : ℕ) (v : Fin n → ℕ) : Type :=
  Σ S : NonemptyPowerset n, Fin (S.1.gcd v)

private lemma card_idx (n : ℕ) (v : Fin n → ℕ) :
    Fintype.card (Idx n v) = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, S.gcd v := by
  unfold Idx
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort (NonemptyPowerset n) (fun S => S.gcd v)]
  unfold NonemptyPowerset
  have hempty : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powerset :=
    Finset.empty_mem_powerset _
  have hadd := Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).powerset)
    (fun S => S.gcd v) hempty
  rw [Finset.gcd_empty, zero_add] at hadd
  exact hadd

private noncomputable def tRep {n : ℕ} {v : Fin n → ℕ} (p : Idx n v) : ℝ :=
  (p.2.1 : ℝ) / ((p.1.1.gcd v : ℕ) : ℝ)

private noncomputable def zRep {n : ℕ} {v : Fin n → ℕ} (p : Idx n v) (i : Fin n) : ℤ :=
  if i ∈ p.1.1 then ⌊tRep p * (v i : ℝ)⌋ - 1 else ⌊tRep p * (v i : ℝ)⌋

private noncomputable def xRep {n : ℕ} {v : Fin n → ℕ} (p : Idx n v) (i : Fin n) : ℝ :=
  tRep p * (v i : ℝ) - (zRep p i : ℝ)

private lemma tRep_bounds {n : ℕ} {v : Fin n → ℕ} (p : Idx n v) :
    0 ≤ tRep p ∧ tRep p < 1 := by
  unfold tRep
  have hg_pos : (0 : ℝ) < ((p.1.1.gcd v : ℕ) : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt p.2.2
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hg_pos)
  · rw [div_lt_one hg_pos]
    exact_mod_cast p.2.2

private lemma xRep_eq_one_of_mem {n : ℕ} {v : Fin n → ℕ} (p : Idx n v)
    {i : Fin n} (hi : i ∈ p.1.1) : xRep p i = 1 := by
  unfold xRep zRep
  rw [if_pos hi]
  have hdvd_vi : p.1.1.gcd v ∣ v i := Finset.gcd_dvd (f := v) hi
  rcases hdvd_vi with ⟨q, hq⟩
  have hg_ne : ((p.1.1.gcd v : ℕ) : ℝ) ≠ 0 := by
    have : 0 < p.1.1.gcd v := Nat.zero_lt_of_lt p.2.2
    exact_mod_cast (Nat.ne_of_gt this)
  have hmul : tRep p * (v i : ℝ) = (((p.2.1 * q : ℕ) : ℤ) : ℝ) := by
    unfold tRep
    rw [hq]
    push_cast
    field_simp [hg_ne]
  rw [hmul, Int.floor_intCast]
  push_cast
  ring

private lemma xRep_lt_one_of_not_mem {n : ℕ} {v : Fin n → ℕ} (p : Idx n v)
    {i : Fin n} (hi : i ∉ p.1.1) : 0 ≤ xRep p i ∧ xRep p i < 1 := by
  unfold xRep zRep
  rw [if_neg hi]
  constructor
  · linarith [Int.floor_le (tRep p * (v i : ℝ))]
  · linarith [Int.lt_floor_add_one (tRep p * (v i : ℝ))]

private lemma xRep_bounds {n : ℕ} {v : Fin n → ℕ} (p : Idx n v) (i : Fin n) :
    0 ≤ xRep p i ∧ xRep p i ≤ 1 := by
  by_cases hi : i ∈ p.1.1
  · rw [xRep_eq_one_of_mem p hi]
    exact ⟨by norm_num, by norm_num⟩
  · exact ⟨(xRep_lt_one_of_not_mem p hi).1, le_of_lt (xRep_lt_one_of_not_mem p hi).2⟩

private lemma mem_iff_xRep_eq_one {n : ℕ} {v : Fin n → ℕ} (p : Idx n v) (i : Fin n) :
    i ∈ p.1.1 ↔ xRep p i = 1 := by
  constructor
  · exact xRep_eq_one_of_mem p
  · intro hx
    by_contra hi
    have hlt := (xRep_lt_one_of_not_mem p hi).2
    linarith

private lemma zRep_coset_inj {n : ℕ} {v : Fin n → ℕ} (hpos : ∀ i, 0 < v i)
    (p₁ p₂ : Idx n v) (k : ℤ)
    (hk : ∀ i : Fin n, zRep p₁ i - zRep p₂ i = k * (v i : ℤ)) :
    p₁ = p₂ := by
  have hrel : ∀ i : Fin n, (tRep p₁ - tRep p₂ - (k : ℝ)) * (v i : ℝ) = xRep p₁ i - xRep p₂ i := by
    intro i
    have hki : (zRep p₁ i : ℝ) - (zRep p₂ i : ℝ) = (k : ℝ) * (v i : ℝ) := by
      exact_mod_cast hk i
    unfold xRep
    linarith
  have hS1_ne : p₁.1.1.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp p₁.1.2).1
  have hS2_ne : p₂.1.1.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp p₂.1.2).1
  rcases hS1_ne with ⟨i₁, hi₁⟩
  rcases hS2_ne with ⟨i₂, hi₂⟩
  have hle : tRep p₁ - tRep p₂ - (k : ℝ) ≤ 0 := by
    have h1 := hrel i₂
    rw [xRep_eq_one_of_mem p₂ hi₂] at h1
    have h2 : xRep p₁ i₂ ≤ 1 := (xRep_bounds p₁ i₂).2
    have hv2 : (0 : ℝ) < (v i₂ : ℝ) := Nat.cast_pos.mpr (hpos i₂)
    nlinarith
  have hge : 0 ≤ tRep p₁ - tRep p₂ - (k : ℝ) := by
    have h1 := hrel i₁
    rw [xRep_eq_one_of_mem p₁ hi₁] at h1
    have h2 : xRep p₂ i₁ ≤ 1 := (xRep_bounds p₂ i₁).2
    have hv1 : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hpos i₁)
    nlinarith
  have hdiff : tRep p₁ - tRep p₂ = (k : ℝ) := by linarith
  have hb1 := tRep_bounds p₁
  have hb2 := tRep_bounds p₂
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
  have hk_lt : (k : ℝ) < (1 : ℝ) := by linarith
  have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
  have hk0 : k = 0 := by omega
  have ht_eq : tRep p₁ = tRep p₂ := by
    rw [hk0, Int.cast_zero] at hdiff
    linarith
  have hx_eq : ∀ i : Fin n, xRep p₁ i = xRep p₂ i := by
    intro i
    have h1 := hrel i
    rw [hk0, Int.cast_zero, ht_eq] at h1
    simp only [sub_self, zero_mul] at h1
    linarith
  have hS_eq : p₁.1 = p₂.1 := by
    apply Subtype.ext
    ext i
    rw [mem_iff_xRep_eq_one, mem_iff_xRep_eq_one, hx_eq i]
  rcases p₁ with ⟨S₁, a₁⟩
  rcases p₂ with ⟨S₂, a₂⟩
  dsimp at hS_eq ht_eq
  subst hS_eq
  congr 1
  apply Fin.ext
  unfold tRep at ht_eq
  dsimp at ht_eq
  have hg_ne : ((S₁.1.gcd v : ℕ) : ℝ) ≠ 0 := by
    have : 0 < S₁.1.gcd v := Nat.zero_lt_of_lt a₁.2
    exact_mod_cast (Nat.ne_of_gt this)
  have ha_real : (a₁.1 : ℝ) = (a₂.1 : ℝ) := by
    exact (div_left_inj' hg_ne).mp ht_eq
  exact_mod_cast ha_real

private lemma card_quotient_eq {G : Type} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] [Fintype (G ⧸ H)] :
    Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  simpa [Nat.card_eq_fintype_card] using h1

private lemma slope_reduction {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (m : Fin n → ℤ)
    (hnotprop : ∃ i l : Fin n, m i * (v l : ℤ) ≠ m l * (v i : ℤ)) :
    ∃ (a b : ℤ) (j k : Fin n), j ≠ k ∧
      a * (v j : ℤ) + b * m j = a * (v k : ℤ) + b * m k ∧
      ∀ i : Fin n, 0 < a * (v i : ℤ) + b * m i := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := by
    have : 0 < n := by omega
    exact Finset.univ_nonempty_iff.mpr ⟨⟨0, this⟩⟩
  rcases Finset.exists_min_image Finset.univ v huniv_ne with ⟨j, _, hj_min⟩
  have hj_lt : ∀ k : Fin n, k ≠ j → v j < v k := by
    intro k hkj
    have hle : v j ≤ v k := hj_min k (Finset.mem_univ k)
    have hne : v j ≠ v k := fun h => hkj (hinj h.symm)
    omega
  let q : Fin n → ℚ := fun i => (m i : ℚ) / (v i : ℚ)
  have hvq_pos : ∀ i : Fin n, (0 : ℚ) < (v i : ℚ) := fun i => Nat.cast_pos.mpr (hpos i)
  have hmq : ∀ i : Fin n, (m i : ℚ) = q i * (v i : ℚ) := by
    intro i
    unfold q
    exact (div_mul_cancel₀ (m i : ℚ) (ne_of_gt (hvq_pos i))).symm
  have hex_ne : ∃ i₀ : Fin n, q i₀ ≠ q j := by
    by_contra hno
    have hall : ∀ i : Fin n, q i = q j := fun i =>
      Classical.byContradiction fun hne => hno ⟨i, hne⟩
    rcases hnotprop with ⟨i, l, hil⟩
    apply hil
    have hi : q i = q j := hall i
    have hl : q l = q j := hall l
    have hq_eq : (m i : ℚ) * (v l : ℚ) = (m l : ℚ) * (v i : ℚ) := by
      rw [hmq i, hmq l, hi, hl]
      ring
    exact_mod_cast hq_eq
  rcases hex_ne with ⟨i₀, hi₀⟩
  rcases lt_or_gt_of_ne hi₀ with hlt | hgt
  · rcases Finset.exists_min_image Finset.univ q huniv_ne with ⟨k, _, hk_min⟩
    have hqk_lt : q k < q j := lt_of_le_of_lt (hk_min i₀ (Finset.mem_univ i₀)) hlt
    have hjk : j ≠ k := fun h => ne_of_lt hqk_lt (h ▸ rfl)
    have hvjk : v j < v k := hj_lt k hjk.symm
    refine ⟨m j - m k, (v k : ℤ) - (v j : ℤ), j, k, hjk, by ring, ?_⟩
    intro i
    suffices hq_pos : (0 : ℚ) < (((m j - m k) * (v i : ℤ) + ((v k : ℤ) - (v j : ℤ)) * m i : ℤ) : ℚ) by
      exact_mod_cast hq_pos
    push_cast
    rw [hmq i, hmq j, hmq k]
    have hfac : (q j * (v j : ℚ) - q k * (v k : ℚ)) * (v i : ℚ) +
        ((v k : ℚ) - (v j : ℚ)) * (q i * (v i : ℚ)) =
        (v i : ℚ) * (((v k : ℚ) - (v j : ℚ)) * (q i - q k) + (v j : ℚ) * (q j - q k)) := by
      ring
    rw [hfac]
    have hvkj : (0 : ℚ) < (v k : ℚ) - (v j : ℚ) := by
      exact sub_pos.mpr (Nat.cast_lt.mpr hvjk)
    have hqik : (0 : ℚ) ≤ q i - q k := sub_nonneg.mpr (hk_min i (Finset.mem_univ i))
    have hqjk : (0 : ℚ) < q j - q k := sub_pos.mpr hqk_lt
    have hinner : (0 : ℚ) < ((v k : ℚ) - (v j : ℚ)) * (q i - q k) + (v j : ℚ) * (q j - q k) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hvkj) hqik) (mul_pos (hvq_pos j) hqjk)
    exact mul_pos (hvq_pos i) hinner
  · rcases Finset.exists_max_image Finset.univ q huniv_ne with ⟨k, _, hk_max⟩
    have hqk_gt : q j < q k := lt_of_lt_of_le hgt (hk_max i₀ (Finset.mem_univ i₀))
    have hjk : j ≠ k := fun h => ne_of_lt hqk_gt (h ▸ rfl)
    have hvjk : v j < v k := hj_lt k hjk.symm
    refine ⟨m k - m j, (v j : ℤ) - (v k : ℤ), j, k, hjk, by ring, ?_⟩
    intro i
    suffices hq_pos : (0 : ℚ) < (((m k - m j) * (v i : ℤ) + ((v j : ℤ) - (v k : ℤ)) * m i : ℤ) : ℚ) by
      exact_mod_cast hq_pos
    push_cast
    rw [hmq i, hmq j, hmq k]
    have hfac : (q k * (v k : ℚ) - q j * (v j : ℚ)) * (v i : ℚ) +
        ((v j : ℚ) - (v k : ℚ)) * (q i * (v i : ℚ)) =
        (v i : ℚ) * (((v k : ℚ) - (v j : ℚ)) * (q k - q i) + (v j : ℚ) * (q k - q j)) := by
      ring
    rw [hfac]
    have hvkj : (0 : ℚ) < (v k : ℚ) - (v j : ℚ) := by
      exact sub_pos.mpr (Nat.cast_lt.mpr hvjk)
    have hqki : (0 : ℚ) ≤ q k - q i := sub_nonneg.mpr (hk_max i (Finset.mem_univ i))
    have hqkj : (0 : ℚ) < q k - q j := sub_pos.mpr hqk_gt
    have hinner : (0 : ℚ) < ((v k : ℚ) - (v j : ℚ)) * (q k - q i) + (v j : ℚ) * (q k - q j) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hvkj) hqki) (mul_pos (hvq_pos j) hqkj)
    exact mul_pos (hvq_pos i) hinner

theorem solution(n : ℕ) (hn : 1 ≤ n) (h : LRC (n - 1))
    (v : Fin n → ℕ) (hpos : ∀ i, 0 < v i)
    (hgcd : Finset.gcd Finset.univ v = 1)
    (hsum : (∑ S ∈ Finset.univ.powerset, Finset.gcd S v) > Nat.choose (n + 1) 2 ^ (n - 1)) :
    ∃ t : ℝ, ∀ i, (1 : ℝ) / (n + 1 : ℝ) ≤ distToNearestInt (t * (v i : ℝ)) := by
  classical
  -- Edge case n = 1 (or non-injective v)
  by_cases hn2 : n = 1
  · subst hn2
    have hpow : (Finset.univ : Finset (Fin 1)).powerset = {∅, Finset.univ} := by decide
    rw [hpow, Finset.sum_pair (by decide), Finset.gcd_empty, hgcd] at hsum
    norm_num at hsum
  have hn_ge2 : 2 ≤ n := by omega
  by_cases hinj : Function.Injective v
  · -- Main injective case
    let M : ℕ := Nat.choose (n + 1) 2
    have h2M : 2 * M = n * (n + 1) := two_mul_choose_succ_two n
    have hM_pos : 0 < M := by
      have : 0 < n * (n + 1) := by positivity
      omega
    have : NeZero M := ⟨Nat.ne_of_gt hM_pos⟩
    rcases finset_gcd_bezout (Finset.univ : Finset (Fin n)) v with ⟨c, hc⟩
    rw [hgcd] at hc
    dsimp at hc
    let φ : ZMod M →+ (Fin n → ZMod M) :=
      { toFun := fun a i => a * (v i : ZMod M)
        map_zero' := by ext i; simp
        map_add' := by intro a b; ext i; simp [add_mul] }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have hc_mod : ∑ i : Fin n, (c i : ZMod M) * (v i : ZMod M) = 1 := by
        have := congr_arg (Int.cast : ℤ → ZMod M) hc
        simpa using this
      have ha : ∑ i : Fin n, (c i : ZMod M) * φ a i = a := by
        change ∑ i : Fin n, (c i : ZMod M) * (a * (v i : ZMod M)) = a
        have : ∑ i : Fin n, (c i : ZMod M) * (a * (v i : ZMod M)) =
            a * ∑ i : Fin n, (c i : ZMod M) * (v i : ZMod M) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [this, hc_mod, mul_one]
      have hb : ∑ i : Fin n, (c i : ZMod M) * φ b i = b := by
        change ∑ i : Fin n, (c i : ZMod M) * (b * (v i : ZMod M)) = b
        have : ∑ i : Fin n, (c i : ZMod M) * (b * (v i : ZMod M)) =
            b * ∑ i : Fin n, (c i : ZMod M) * (v i : ZMod M) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [this, hc_mod, mul_one]
      rw [← ha, ← hb, hab]
    let H : AddSubgroup (Fin n → ZMod M) := φ.range
    have hcard_H : Fintype.card H = M := by
      have heq := Fintype.card_of_bijective (f := φ.rangeRestrict)
        ⟨fun a b h => hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩
      rw [← heq, ZMod.card M]
    have hcard_G : Fintype.card (Fin n → ZMod M) = M ^ n := by
      simp [ZMod.card M]
    have hcard_Q : Fintype.card ((Fin n → ZMod M) ⧸ H) = M ^ (n - 1) := by
      have hlag := card_quotient_eq H
      rw [hcard_G, hcard_H] at hlag
      have hpow : M ^ n = M ^ (n - 1) * M := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hpow] at hlag
      exact Nat.mul_right_cancel hM_pos hlag.symm
    let f : Idx n v → ((Fin n → ZMod M) ⧸ H) := fun p =>
      QuotientAddGroup.mk (fun i => (zRep p i : ZMod M))
    have hlt_card : Fintype.card ((Fin n → ZMod M) ⧸ H) < Fintype.card (Idx n v) := by
      rw [hcard_Q, card_idx]
      exact hsum
    rcases Fintype.exists_ne_map_eq_of_card_lt f hlt_card with ⟨p₁, p₂, hp_ne, hfp⟩
    have hmem_H : (fun i => ((zRep p₁ i - zRep p₂ i : ℤ) : ZMod M)) ∈ H := by
      have hq := (QuotientAddGroup.eq (s := H)).mp hfp.symm
      convert hq using 1
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Int.cast_sub]
      ring
    rcases hmem_H with ⟨a_mod, ha_mod⟩
    let r : ℤ := (a_mod.val : ℤ)
    have hr_cast : (r : ZMod M) = a_mod := by
      unfold r
      simp
    have hdvd : ∀ i : Fin n, (M : ℤ) ∣ (zRep p₁ i - zRep p₂ i - r * (v i : ℤ)) := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hi := congr_fun ha_mod i
      dsimp [φ] at hi
      push_cast at hi ⊢
      rw [hr_cast, hi]
      ring
    let m : Fin n → ℤ := fun i => (zRep p₁ i - zRep p₂ i - r * (v i : ℤ)) / (M : ℤ)
    have hm_eq : ∀ i : Fin n, zRep p₁ i - zRep p₂ i = (M : ℤ) * m i + r * (v i : ℤ) := by
      intro i
      have hmul := Int.mul_ediv_cancel' (hdvd i)
      linarith
    have hnotprop : ∃ i l : Fin n, m i * (v l : ℤ) ≠ m l * (v i : ℤ) := by
      by_contra hno
      have hprop : ∀ i l : Fin n, m i * (v l : ℤ) = m l * (v i : ℤ) := fun i l =>
        Classical.byContradiction fun hne => hno ⟨i, l, hne⟩
      let d : ℤ := ∑ l : Fin n, c l * m l
      have hmd : ∀ i : Fin n, m i = d * (v i : ℤ) := by
        intro i
        calc
          m i = m i * 1 := (mul_one _).symm
          _ = m i * ∑ l : Fin n, c l * (v l : ℤ) := by rw [hc]
          _ = ∑ l : Fin n, c l * (m i * (v l : ℤ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
          _ = ∑ l : Fin n, c l * (m l * (v i : ℤ)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hprop i l]
          _ = (∑ l : Fin n, c l * m l) * (v i : ℤ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
          _ = d * (v i : ℤ) := rfl
      have hcoset : ∀ i : Fin n, zRep p₁ i - zRep p₂ i = ((M : ℤ) * d + r) * (v i : ℤ) := by
        intro i
        rw [hm_eq i, hmd i]
        ring
      exact hp_ne (zRep_coset_inj hpos p₁ p₂ ((M : ℤ) * d + r) hcoset)
    let τ : ℝ := ((r : ℝ) - (tRep p₁ - tRep p₂)) / (M : ℝ)
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hτ_bound : ∀ i : Fin n,
        |(m i : ℝ) + τ * (v i : ℝ)| ≤ 2 / ((n : ℝ) * (n + 1 : ℝ)) := by
      intro i
      have h1 : (M : ℝ) * ((m i : ℝ) + τ * (v i : ℝ)) = xRep p₂ i - xRep p₁ i := by
        have hmi : (zRep p₁ i : ℝ) - (zRep p₂ i : ℝ) = (M : ℝ) * (m i : ℝ) + (r : ℝ) * (v i : ℝ) := by
          exact_mod_cast hm_eq i
        unfold τ xRep
        have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_real_pos
        field_simp [hM_ne]
        linarith
      have hx1 := xRep_bounds p₁ i
      have hx2 := xRep_bounds p₂ i
      have habs_x : |xRep p₂ i - xRep p₁ i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs_m : (M : ℝ) * |(m i : ℝ) + τ * (v i : ℝ)| ≤ 1 := by
        rw [← abs_of_pos hM_real_pos, ← abs_mul, h1]
        exact habs_x
      have h2M_real : (2 : ℝ) * (M : ℝ) = (n : ℝ) * (n + 1 : ℝ) := by
        exact_mod_cast h2M
      have hnn_pos : (0 : ℝ) < (n : ℝ) * (n + 1 : ℝ) := by positivity
      rw [le_div_iff₀ hnn_pos, ← h2M_real]
      linarith
    rcases slope_reduction hn_ge2 v hpos hinj m hnotprop with ⟨a, b, j, k, hjk, hjk_eq, hw_int_pos⟩
    let w : Fin n → ℕ := fun i => (a * (v i : ℤ) + b * m i).toNat
    have hw_cast : ∀ i : Fin n, ((w i : ℕ) : ℤ) = a * (v i : ℤ) + b * m i := by
      intro i
      exact Int.toNat_of_nonneg (le_of_lt (hw_int_pos i))
    have hw_pos : ∀ i : Fin n, 0 < w i := by
      intro i
      have : (0 : ℤ) < ((w i : ℕ) : ℤ) := by rw [hw_cast i]; exact hw_int_pos i
      exact_mod_cast this
    have hw_card : (Finset.univ.image w).card ≤ n - 1 := by
      have hw_jk : w j = w k := by
        have : ((w j : ℕ) : ℤ) = ((w k : ℕ) : ℤ) := by rw [hw_cast j, hw_cast k, hjk_eq]
        exact_mod_cast this
      have hsub : Finset.univ.image w ⊆ (Finset.univ.erase k).image w := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        by_cases hik : i = k
        · subst hik
          rw [← hw_jk]
          exact Finset.mem_image_of_mem w (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
        · exact Finset.mem_image_of_mem w (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
      calc
        (Finset.univ.image w).card ≤ ((Finset.univ.erase k).image w).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase k).card := Finset.card_image_le
        _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    rcases lrc_of_le (n - 1) h w hw_pos hw_card with ⟨θ, hθ⟩
    let s₀ : ℝ := θ * (b : ℝ)
    let k_int : ℤ := ⌊s₀ + 1 / 2⌋
    let c_shift : ℝ := (k_int : ℝ) - s₀
    have hc_abs : |c_shift| ≤ 1 / 2 := by
      unfold c_shift k_int
      rw [abs_le]
      constructor
      · linarith [Int.lt_floor_add_one (s₀ + 1 / 2)]
      · linarith [Int.floor_le (s₀ + 1 / 2)]
    let t : ℝ := θ * (a : ℝ) + c_shift * τ
    refine ⟨t, fun i => ?_⟩
    have hθ_i : (1 : ℝ) / (n : ℝ) ≤ distToNearestInt (θ * (w i : ℝ)) := by
      have hi := hθ i
      have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        exact_mod_cast this
      rwa [hn_sub] at hi
    have herr : |(t * (v i : ℝ) + ((k_int * m i : ℤ) : ℝ)) - θ * (w i : ℝ)| ≤
        1 / ((n : ℝ) * (n + 1 : ℝ)) := by
      have hw_real : (w i : ℝ) = (a : ℝ) * (v i : ℝ) + (b : ℝ) * (m i : ℝ) := by
        have := congr_arg (Int.cast : ℤ → ℝ) (hw_cast i)
        simpa using this
      have hid : (t * (v i : ℝ) + ((k_int * m i : ℤ) : ℝ)) - θ * (w i : ℝ) =
          c_shift * ((m i : ℝ) + τ * (v i : ℝ)) := by
        rw [hw_real]
        unfold t c_shift s₀
        push_cast
        ring
      rw [hid, abs_mul]
      calc
        |c_shift| * |(m i : ℝ) + τ * (v i : ℝ)|
            ≤ (1 / 2 : ℝ) * (2 / ((n : ℝ) * (n + 1 : ℝ))) :=
          mul_le_mul hc_abs (hτ_bound i) (abs_nonneg _) (by norm_num)
        _ = 1 / ((n : ℝ) * (n + 1 : ℝ)) := by ring
    have happrox := distToNearestInt_of_approx (t * (v i : ℝ)) (θ * (w i : ℝ))
      ((1 : ℝ) / (n : ℝ)) (1 / ((n : ℝ) * (n + 1 : ℝ))) (k_int * m i) hθ_i herr
    have hfrac : (1 : ℝ) / (n + 1 : ℝ) =
        (1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) * (n + 1 : ℝ)) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn0, hn1]
      ring
    linarith
  · -- Non-injective v case
    have hcard : (Finset.univ.image v).card ≤ n - 1 := by
      have hle : (Finset.univ.image v).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_image_le
      have hne : (Finset.univ.image v).card ≠ (Finset.univ : Finset (Fin n)).card := by
        intro heq
        apply hinj
        have hinjOn := Finset.card_image_iff.mp heq
        intro i j hij
        exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
      simp only [Finset.card_univ, Fintype.card_fin] at hle hne
      omega
    rcases lrc_of_le (n - 1) h v hpos hcard with ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    have hi := ht i
    have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast this
    rw [hn_sub] at hi
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle_div : (1 : ℝ) / (n + 1 : ℝ) ≤ (1 : ℝ) / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by linarith)
    exact le_trans hle_div hi
