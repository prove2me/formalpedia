-- Prove2me | solution 1 for Prove2MeAlexanderssonTransportation.exact_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T03:39:21.676115+00:00
-- url     : https://prove2.me/submissions/f579ce3a-a554-446a-a2b7-74af86fe5e66

import Definitions.hex_5c.hex_0f.Def_Prove2MeAlexanderssonTransportation
import Mathlib

set_option autoImplicit false

namespace Prove2MeAlexanderssonTransportation

open Finset

lemma card_AD (n k : ℕ) : (Finset.Nat.antidiagonalTuple n k).card = (n + k - 1).choose k := by
  classical
  have h := Sym.card_sym_eq_choose (α := Fin n) k
  rw [Fintype.card_fin] at h
  rw [← h, ← Nat.card_eq_fintype_card, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquivRight ?_).trans (Sym.equivNatSumOfFintype (Fin n) k).symm
  intro x
  simp [Finset.Nat.mem_antidiagonalTuple]

abbrev AD (n k : ℕ) : Finset (Fin n → ℕ) := Finset.Nat.antidiagonalTuple n k

lemma card_fiber (m k a : ℕ) (ha : a ≤ k) :
    ((AD (m+1) k).filter (fun u => u 0 = a)).card = (AD m (k-a)).card := by
  refine Finset.card_nbij' (fun u => Fin.tail u) (fun w => Fin.cons a w) ?_ ?_ ?_ ?_
  · intro u hu
    have hu' := Finset.mem_coe.1 hu
    simp only [mem_filter, Finset.Nat.mem_antidiagonalTuple] at hu'
    rw [Fin.sum_univ_succ] at hu'
    rw [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple]
    simp only [Fin.tail]
    omega
  · intro w hw
    have hw' := Finset.mem_coe.1 hw
    simp only [Finset.Nat.mem_antidiagonalTuple] at hw'
    rw [Finset.mem_coe, mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine ⟨?_, trivial⟩
    rw [hw']
    omega
  · intro u hu
    have hu' := Finset.mem_coe.1 hu
    simp only [mem_filter] at hu'
    rw [← hu'.2]
    exact Fin.cons_self_tail u
  · intro w hw
    simp

def PS (m k : ℕ) : Finset ((Fin (m+1) → ℕ) × (Fin (m+1) → ℕ)) := AD (m+1) k ×ˢ AD (m+1) k

def Bd (m k : ℕ) (j : Fin (m+1)) : Finset ((Fin (m+1) → ℕ) × (Fin (m+1) → ℕ)) :=
  (PS m k).filter (fun p => k + 1 ≤ p.1 j + p.2 j)

def Gd (m k : ℕ) : Finset ((Fin (m+1) → ℕ) × (Fin (m+1) → ℕ)) :=
  (PS m k).filter (fun p => ∀ j : Fin (m+1), j ≠ 0 → p.1 j + p.2 j ≤ k)

lemma card_PS (m k : ℕ) : (PS m k).card = ((m + k).choose k)^2 := by
  unfold PS
  rw [Finset.card_product, card_AD]
  have : m + 1 + k - 1 = m + k := by omega
  rw [this]; ring

lemma card_Bd_zero (m k : ℕ) : (Bd m k 0).card =
    ∑ a ∈ range (k+1), ∑ b ∈ range (k+1),
      if k + 1 ≤ a + b then (AD m (k-a)).card * (AD m (k-b)).card else 0 := by
  classical
  set t : Finset (ℕ × ℕ) := ((range (k+1)) ×ˢ (range (k+1))).filter (fun q => k + 1 ≤ q.1 + q.2) with ht
  have h1 : (Bd m k 0).card = ∑ q ∈ t, ((Bd m k 0).filter (fun p => (p.1 0, p.2 0) = q)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    have hp : p ∈ Bd m k 0 := hp
    simp only [Bd, PS, mem_filter, mem_product, Finset.Nat.mem_antidiagonalTuple] at hp
    rw [Finset.mem_coe]
    simp only [ht, mem_filter, mem_product, mem_range]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have a1 : p.1 0 ≤ ∑ i, p.1 i := Finset.single_le_sum (f := p.1) (fun _ _ => Nat.zero_le _) (mem_univ 0)
    have a2 : p.2 0 ≤ ∑ i, p.2 i := Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (mem_univ 0)
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  rw [h1]
  have h2 : ∀ q ∈ t, ((Bd m k 0).filter (fun p => (p.1 0, p.2 0) = q)).card =
      (AD m (k-q.1)).card * (AD m (k-q.2)).card := by
    intro q hq
    simp only [ht, mem_filter, mem_product, mem_range] at hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    rw [← card_fiber m k q.1 (by omega), ← card_fiber m k q.2 (by omega), ← Finset.card_product]
    congr 1
    ext p
    simp only [Bd, PS, mem_filter, mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      refine ⟨⟨⟨h1, h2⟩, ?_⟩, h3, h4⟩
      omega
  rw [Finset.sum_congr rfl h2]
  rw [ht, Finset.sum_filter, Finset.sum_product]

def swp (m : ℕ) (j : Fin (m+1)) (p : (Fin (m+1) → ℕ) × (Fin (m+1) → ℕ)) :
    (Fin (m+1) → ℕ) × (Fin (m+1) → ℕ) :=
  (fun i => p.1 (Equiv.swap 0 j i), fun i => p.2 (Equiv.swap 0 j i))

lemma swp_mem (m k : ℕ) (j : Fin (m+1)) (p : (Fin (m+1) → ℕ) × (Fin (m+1) → ℕ))
    (hp : p ∈ PS m k) : swp m j p ∈ PS m k := by
  simp only [PS, mem_product, Finset.Nat.mem_antidiagonalTuple, swp] at hp ⊢
  rw [Equiv.sum_comp (Equiv.swap 0 j) p.1, Equiv.sum_comp (Equiv.swap 0 j) p.2]
  exact hp

lemma swp_swp (m : ℕ) (j : Fin (m+1)) (p : (Fin (m+1) → ℕ) × (Fin (m+1) → ℕ)) :
    swp m j (swp m j p) = p := by
  simp [swp]

lemma card_Bd_swap (m k : ℕ) (j : Fin (m+1)) : (Bd m k j).card = (Bd m k 0).card := by
  refine Finset.card_nbij' (swp m j) (swp m j) ?_ ?_ ?_ ?_
  · intro p hp
    have hp : p ∈ Bd m k j := hp
    rw [Finset.mem_coe]
    simp only [Bd, mem_filter] at hp ⊢
    refine ⟨swp_mem m k j p hp.1, ?_⟩
    simpa [swp, add_comm] using hp.2
  · intro p hp
    have hp : p ∈ Bd m k 0 := hp
    rw [Finset.mem_coe]
    simp only [Bd, mem_filter] at hp ⊢
    refine ⟨swp_mem m k j p hp.1, ?_⟩
    simpa [swp] using hp.2
  · intro p hp; exact swp_swp m j p
  · intro p hp; exact swp_swp m j p

lemma Bd_disjoint (m k : ℕ) (i j : Fin (m+1)) (hij : i ≠ j) : Disjoint (Bd m k i) (Bd m k j) := by
  rw [Finset.disjoint_left]
  intro p hi hj
  simp only [Bd, PS, mem_filter, mem_product, Finset.Nat.mem_antidiagonalTuple] at hi hj
  have a1 : p.1 i + p.1 j ≤ ∑ x, p.1 x := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have a2 : p.2 i + p.2 j ≤ ∑ x, p.2 x := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  omega

lemma card_Gd (m k : ℕ) : (Gd m k).card + m * (Bd m k 0).card = (PS m k).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := PS m k)
    (fun p : (Fin (m+1) → ℕ) × (Fin (m+1) → ℕ) => ∀ j : Fin (m+1), j ≠ 0 → p.1 j + p.2 j ≤ k)
  have h2 : (PS m k).filter (fun p => ¬ ∀ j : Fin (m+1), j ≠ 0 → p.1 j + p.2 j ≤ k) =
      (univ.erase (0 : Fin (m+1))).biUnion (fun j => Bd m k j) := by
    ext p
    simp only [mem_filter, mem_biUnion, mem_erase, mem_univ, and_true, Bd]
    constructor
    · rintro ⟨hp, hn⟩
      push Not at hn
      obtain ⟨j, hj, hjk⟩ := hn
      exact ⟨j, hj, hp, hjk⟩
    · rintro ⟨j, hj, hp, hjk⟩
      refine ⟨hp, ?_⟩
      push Not
      exact ⟨j, hj, hjk⟩
  rw [h2, Finset.card_biUnion] at h1
  · have h3 : ∑ j ∈ univ.erase (0 : Fin (m+1)), (Bd m k j).card = m * (Bd m k 0).card := by
      rw [Finset.sum_congr rfl (fun j _ => card_Bd_swap m k j), Finset.sum_const,
        Finset.card_erase_of_mem (mem_univ _)]
      simp
    rw [h3] at h1
    exact h1
  · intro i hi j hj hij
    exact Bd_disjoint m k i j hij

def colv (m k : ℕ) (j : Fin (m+1)) : ℕ := if j = 0 then 2*k else k

def frow (m k : ℕ) (p : (Fin (m+1) → ℕ) × (Fin (m+1) → ℕ)) : Fin 3 → Fin (m+1) → ℕ :=
  ![p.1, p.2, fun j => colv m k j - p.1 j - p.2 j]

lemma sum_colv (m k : ℕ) : ∑ j, colv m k j = 2*k + m*k := by
  unfold colv
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

lemma frow_inj (m k : ℕ) : Function.Injective (frow m k) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [frow] at h0 h1
  exact Prod.ext (by simpa using h0) (by simpa using h1)

lemma set_eq (m k : ℕ) : {a : Fin 3 → Fin (m+1) → ℕ | Margins m k a} = ↑((Gd m k).image (frow m k)) := by
  ext a
  simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨(a 0, a 1), ?_, ?_⟩
    · have r0 := hr 0
      have r1 := hr 1
      simp only [Fin.sum_univ_three] at hc
      simp only [Gd, PS, mem_filter, mem_product, Finset.Nat.mem_antidiagonalTuple]
      simp at r0 r1
      refine ⟨⟨r0, r1⟩, ?_⟩
      intro j hj
      have := hc j
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hj', if_false] at this
      omega
    · funext i j
      have hcj := hc j
      simp only [Fin.sum_univ_three] at hcj
      have e : ((j : ℕ) = 0) ↔ j = 0 := Fin.val_eq_zero_iff
      simp only [e] at hcj
      fin_cases i
      · simp [frow]
      · simp [frow]
      · simp only [frow, colv]
        simp
        omega
  · rintro ⟨p, hp, rfl⟩
    simp only [Gd, PS, mem_filter, mem_product, Finset.Nat.mem_antidiagonalTuple] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have b0 : ∀ j, p.1 j + p.2 j ≤ colv m k j := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have a1 : p.1 0 ≤ ∑ i, p.1 i := Finset.single_le_sum (f := p.1) (fun _ _ => Nat.zero_le _) (mem_univ 0)
        have a2 : p.2 0 ≤ ∑ i, p.2 i := Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (mem_univ 0)
        simp only [colv]; simp; omega
      · have := h3 j hj
        simp only [colv, hj, if_false]; exact this
    have hsum : ∑ j, (colv m k j - p.1 j - p.2 j) + ∑ j, p.1 j + ∑ j, p.2 j = ∑ j, colv m k j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have := b0 j
      omega
    rw [sum_colv] at hsum
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [frow] using h1
      · simpa [frow] using h2
      · simp only [frow]
        simp
        simp only [Fin.sum_univ_succ] at *
        omega
    · intro j
      simp only [Fin.sum_univ_three, frow]
      simp
      have := b0 j
      simp only [colv] at this ⊢
      omega

lemma ncard_eq (m k : ℕ) : Set.ncard {a : Fin 3 → Fin (m+1) → ℕ | Margins m k a} = (Gd m k).card := by
  rw [set_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ (frow_inj m k)]

def cb (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma cb_eq (n k : ℕ) : cb n k = n.choose k := by
  unfold cb
  rw [Nat.choose_eq_descFactorial_div_factorial]

def Fk (k : ℕ) : ℕ := (cb (12+k) k)^2 - 12 * ∑ a ∈ range (k+1), ∑ b ∈ range (k+1),
    if k+1 ≤ a+b then cb (11+(k-a)) (k-a) * cb (11+(k-b)) (k-b) else 0

def coefZ (j : ℕ) : ℤ := ∑ r ∈ range (j+1), (-1 : ℤ)^r * (cb 25 r : ℤ) * (Fk (j-r) : ℤ)

def tbl (j : ℕ) : ℤ := if j ≤ 12 then (cb 12 j : ℤ)^2 - (if j = 1 then 12 else 0) else 0

lemma coefZ_table : ∀ j ∈ range 25, coefZ j = tbl j := by
  decide +kernel

lemma dil (k : ℕ) : dilationCount 12 k = Fk k := by
  unfold dilationCount
  rw [ncard_eq]
  have h1 := card_Gd 12 k
  rw [card_PS, card_Bd_zero] at h1
  have h2 : ∀ a ∈ range (k+1), (AD 12 (k-a)).card = (11 + (k-a)).choose (k-a) := by
    intro a _
    rw [card_AD]
    congr 1
    omega
  have h3 : ∑ a ∈ range (k+1), ∑ b ∈ range (k+1),
      (if k + 1 ≤ a + b then (AD 12 (k-a)).card * (AD 12 (k-b)).card else 0) =
      ∑ a ∈ range (k+1), ∑ b ∈ range (k+1),
      (if k + 1 ≤ a + b then (11 + (k-a)).choose (k-a) * (11 + (k-b)).choose (k-b) else 0) := by
    refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
    rw [h2 a ha, h2 b hb]
  rw [h3] at h1
  unfold Fk
  simp only [cb_eq]
  omega

noncomputable def Qc : Polynomial ℂ := ∑ j ∈ range 13, Polynomial.C ((tbl j : ℤ) : ℂ) * Polynomial.X ^ j

lemma hStar_eq : hStar 12 = Qc := by
  unfold hStar Qc
  have h1 : ∀ j ∈ range (2*12+1), (∑ r ∈ range (j+1), (-1 : ℂ)^r * ((2*12+1).choose r : ℂ) *
      (dilationCount 12 (j-r) : ℂ)) = ((tbl j : ℤ) : ℂ) := by
    intro j hj
    have := coefZ_table j (by simpa using hj)
    rw [← this]
    unfold coefZ
    push_cast
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [dil, cb_eq]
  rw [Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have : range (2*12+1) = range 13 ∪ Finset.Ico 13 25 := by
    ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [this, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x; simp only [mem_range, mem_Ico]; omega)]
  have h0 : ∑ x ∈ Finset.Ico 13 25, Polynomial.C ((tbl x : ℤ) : ℂ) * Polynomial.X ^ x = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    simp only [mem_Ico] at hx
    have : tbl x = 0 := by unfold tbl; rw [if_neg (by omega)]
    simp [this]
  rw [h0, add_zero]

end Prove2MeAlexanderssonTransportation

namespace Alx
open Polynomial

noncomputable def Q : Polynomial ℝ := Polynomial.C (1:ℝ) * Polynomial.X^12 + Polynomial.C (144:ℝ) * Polynomial.X^11 + Polynomial.C (4356:ℝ) * Polynomial.X^10 + Polynomial.C (48400:ℝ) * Polynomial.X^9 + Polynomial.C (245025:ℝ) * Polynomial.X^8 + Polynomial.C (627264:ℝ) * Polynomial.X^7 + Polynomial.C (853776:ℝ) * Polynomial.X^6 + Polynomial.C (627264:ℝ) * Polynomial.X^5 + Polynomial.C (245025:ℝ) * Polynomial.X^4 + Polynomial.C (48400:ℝ) * Polynomial.X^3 + Polynomial.C (4356:ℝ) * Polynomial.X^2 + Polynomial.C (132:ℝ) * Polynomial.X^1 + Polynomial.C (1:ℝ) * Polynomial.X^0

lemma evalQ (x : ℝ) : Q.eval x = (1:ℝ) * x^12 + (144:ℝ) * x^11 + (4356:ℝ) * x^10 + (48400:ℝ) * x^9 + (245025:ℝ) * x^8 + (627264:ℝ) * x^7 + (853776:ℝ) * x^6 + (627264:ℝ) * x^5 + (245025:ℝ) * x^4 + (48400:ℝ) * x^3 + (4356:ℝ) * x^2 + (132:ℝ) * x^1 + (1:ℝ) * x^0 := by
  simp [Q]

lemma ivt (a b : ℝ) (hab : a < b) (h : Q.eval a * Q.eval b < 0) :
    ∃ r, a < r ∧ r < b ∧ Q.eval r = 0 := by
  have hc : ContinuousOn (fun x => Q.eval x) (Set.Icc a b) := Q.continuous.continuousOn
  have ha : Q.eval a ≠ 0 := by intro h0; rw [h0] at h; simp at h
  have hb : Q.eval b ≠ 0 := by intro h0; rw [h0] at h; simp at h
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have hb' : 0 < Q.eval b := by
      by_contra hb'
      push Not at hb'
      nlinarith
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc hab.le hc (show (0:ℝ) ∈ Set.Icc (Q.eval a) (Q.eval b) from ⟨ha'.le, hb'.le⟩)
    refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, e⟩
    · rintro rfl; exact ha e
    · rintro rfl; exact hb e
  · have hb' : Q.eval b < 0 := by
      by_contra hb'
      push Not at hb'
      nlinarith
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' hab.le hc (show (0:ℝ) ∈ Set.Icc (Q.eval b) (Q.eval a) from ⟨hb'.le, ha'.le⟩)
    refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, e⟩
    · rintro rfl; exact ha e
    · rintro rfl; exact hb e

noncomputable def lo : Fin 10 → ℝ := ![(-10746361/100000:ℝ), (-1985882/100000:ℝ), (-769198/100000:ℝ), (-384635/100000:ℝ), (-216368/100000:ℝ), (-128702/100000:ℝ), (-77209/100000:ℝ), (-48035/100000:ℝ), (-3569/100000:ℝ), (-1128/100000:ℝ)]
noncomputable def hi : Fin 10 → ℝ := ![(-10746360/100000:ℝ), (-1985881/100000:ℝ), (-769197/100000:ℝ), (-384634/100000:ℝ), (-216367/100000:ℝ), (-128701/100000:ℝ), (-77208/100000:ℝ), (-48034/100000:ℝ), (-3568/100000:ℝ), (-1127/100000:ℝ)]

lemma roots_exist : ∀ i : Fin 10, ∃ r, lo i < r ∧ r < hi i ∧ Q.eval r = 0 := by
  intro i
  fin_cases i <;> (apply ivt <;> simp only [lo, hi, evalQ] <;> norm_num)

lemma Q_monic : Q.Monic := by
  unfold Q
  monicity!

lemma Q_natDeg : Q.natDegree = 12 := by
  unfold Q
  compute_degree!

lemma Q_coeff11 : Q.coeff 11 = 144 := by
  simp [Q, coeff_X_pow, coeff_C_mul, coeff_one]

lemma hi_lo : ∀ i j : Fin 10, i < j → hi i ≤ lo j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | (exfalso; revert hij; decide)
    | (simp [lo, hi]; norm_num)

lemma struct : ∃ (r : Fin 10 → ℝ) (q : Polynomial ℝ), q.Monic ∧ q.natDegree = 2 ∧
    Q = (∏ i, (X - C (r i))) * q ∧ (∀ i, lo i < r i ∧ r i < hi i) ∧ q.coeff 1 = 144 + ∑ i, r i ∧
    ∀ x, q.eval x = x^2 + q.coeff 1 * x + q.coeff 0 := by
  choose r hr using roots_exist
  have hmono : StrictMono r := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have h1 := (hr i.castSucc).2.1
    have h2 := (hr i.succ).1
    have h3 : hi i.castSucc ≤ lo i.succ := hi_lo _ _ (Fin.castSucc_lt_succ)
    linarith
  have hinj : Function.Injective r := hmono.injective
  have hdvd : (∏ i, (X - C (r i))) ∣ Q :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj)
      (fun i => dvd_iff_isRoot.2 (hr i).2.2)
  obtain ⟨q, hq⟩ := hdvd
  have hP : (∏ i, (X - C (r i))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hqm : q.Monic := hP.of_mul_monic_left (hq ▸ Q_monic)
  have hPdeg : (∏ i, (X - C (r i))).natDegree = 10 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hqdeg : q.natDegree = 2 := by
    have := Q_natDeg
    rw [hq, natDegree_mul hP.ne_zero hqm.ne_zero, hPdeg] at this
    omega
  have hnext : Q.nextCoeff = (∏ i, (X - C (r i))).nextCoeff + q.nextCoeff := by
    rw [hq]; exact Monic.nextCoeff_mul hP hqm
  rw [prod_X_sub_C_nextCoeff, Polynomial.nextCoeff_of_natDegree_pos (by rw [Q_natDeg]; norm_num),
    Polynomial.nextCoeff_of_natDegree_pos (by rw [hqdeg]; norm_num), Q_natDeg, hqdeg, Q_coeff11] at hnext
  refine ⟨r, q, hqm, hqdeg, hq, fun i => ⟨(hr i).1, (hr i).2.1⟩, by simpa using (by linarith : q.coeff 1 = 144 + ∑ i, r i), ?_⟩
  intro x
  have := hqm.as_sum
  rw [hqdeg] at this
  conv_lhs => rw [this]
  simp [Finset.sum_range_succ]
  ring

lemma Ubound : ((-1946/10000:ℝ) - (-10746361/100000:ℝ)) * ((-1946/10000:ℝ) - (-1985882/100000:ℝ)) * ((-1946/10000:ℝ) - (-769198/100000:ℝ)) * ((-1946/10000:ℝ) - (-384635/100000:ℝ)) * ((-1946/10000:ℝ) - (-216368/100000:ℝ)) * ((-1946/10000:ℝ) - (-128702/100000:ℝ)) * ((-1946/10000:ℝ) - (-77209/100000:ℝ)) * ((-1946/10000:ℝ) - (-48035/100000:ℝ)) * ((-3568/100000:ℝ) - (-1946/10000:ℝ)) * ((-1127/100000:ℝ) - (-1946/10000:ℝ)) ≤ (598:ℝ) := by norm_num

lemma chain (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 U0 U1 U2 U3 U4 U5 U6 U7 U8 U9 : ℝ) (h0 : 0 < f0) (k0 : f0 ≤ U0) (h1 : 0 < f1) (k1 : f1 ≤ U1) (h2 : 0 < f2) (k2 : f2 ≤ U2) (h3 : 0 < f3) (k3 : f3 ≤ U3) (h4 : 0 < f4) (k4 : f4 ≤ U4) (h5 : 0 < f5) (k5 : f5 ≤ U5) (h6 : 0 < f6) (k6 : f6 ≤ U6) (h7 : 0 < f7) (k7 : f7 ≤ U7) (h8 : 0 < f8) (k8 : f8 ≤ U8) (h9 : 0 < f9) (k9 : f9 ≤ U9) :
    f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 * f8 * f9 ≤ U0 * U1 * U2 * U3 * U4 * U5 * U6 * U7 * U8 * U9 := by
  have p1 : 0 < f0 * f1 := mul_pos h0 h1
  have s1 : f0 * f1 ≤ U0 * U1 := mul_le_mul k0 k1 h1.le (by linarith)
  have s2 : f0 * f1 * f2 ≤ U0 * U1 * U2 := mul_le_mul s1 k2 (h2).le (by have := p1; linarith)
  have p2 : 0 < f0 * f1 * f2 := mul_pos p1 h2
  have s3 : f0 * f1 * f2 * f3 ≤ U0 * U1 * U2 * U3 := mul_le_mul s2 k3 (h3).le (by have := p2; linarith)
  have p3 : 0 < f0 * f1 * f2 * f3 := mul_pos p2 h3
  have s4 : f0 * f1 * f2 * f3 * f4 ≤ U0 * U1 * U2 * U3 * U4 := mul_le_mul s3 k4 (h4).le (by have := p3; linarith)
  have p4 : 0 < f0 * f1 * f2 * f3 * f4 := mul_pos p3 h4
  have s5 : f0 * f1 * f2 * f3 * f4 * f5 ≤ U0 * U1 * U2 * U3 * U4 * U5 := mul_le_mul s4 k5 (h5).le (by have := p4; linarith)
  have p5 : 0 < f0 * f1 * f2 * f3 * f4 * f5 := mul_pos p4 h5
  have s6 : f0 * f1 * f2 * f3 * f4 * f5 * f6 ≤ U0 * U1 * U2 * U3 * U4 * U5 * U6 := mul_le_mul s5 k6 (h6).le (by have := p5; linarith)
  have p6 : 0 < f0 * f1 * f2 * f3 * f4 * f5 * f6 := mul_pos p5 h6
  have s7 : f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 ≤ U0 * U1 * U2 * U3 * U4 * U5 * U6 * U7 := mul_le_mul s6 k7 (h7).le (by have := p6; linarith)
  have p7 : 0 < f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 := mul_pos p6 h7
  have s8 : f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 * f8 ≤ U0 * U1 * U2 * U3 * U4 * U5 * U6 * U7 * U8 := mul_le_mul s7 k8 (h8).le (by have := p7; linarith)
  have p8 : 0 < f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 * f8 := mul_pos p7 h8
  have s9 : f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 * f8 * f9 ≤ U0 * U1 * U2 * U3 * U4 * U5 * U6 * U7 * U8 * U9 := mul_le_mul s8 k9 (h9).le (by have := p8; linarith)
  have p9 : 0 < f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 * f8 * f9 := mul_pos p8 h9
  exact s9

lemma numeric (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 x0 b c : ℝ) (hx0 : x0 = -1946/10000) (l0 : (-10746361/100000:ℝ) < r0) (u0 : r0 < -10746360/100000) (l1 : (-1985882/100000:ℝ) < r1) (u1 : r1 < -1985881/100000) (l2 : (-769198/100000:ℝ) < r2) (u2 : r2 < -769197/100000) (l3 : (-384635/100000:ℝ) < r3) (u3 : r3 < -384634/100000) (l4 : (-216368/100000:ℝ) < r4) (u4 : r4 < -216367/100000) (l5 : (-128702/100000:ℝ) < r5) (u5 : r5 < -128701/100000) (l6 : (-77209/100000:ℝ) < r6) (u6 : r6 < -77208/100000) (l7 : (-48035/100000:ℝ) < r7) (u7 : r7 < -48034/100000) (l8 : (-3569/100000:ℝ) < r8) (u8 : r8 < -3568/100000) (l9 : (-1128/100000:ℝ) < r9) (u9 : r9 < -1127/100000)
    (hb : b = 144 + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9))
    (hQ : (14960/100000:ℝ) < ((x0 - r0) * (x0 - r1) * (x0 - r2) * (x0 - r3) * (x0 - r4) * (x0 - r5) * (x0 - r6) * (x0 - r7) * (x0 - r8) * (x0 - r9)) * (x0^2 + b * x0 + c)) :
    ∀ x : ℝ, x^2 + b * x + c ≠ 0 := by
  have p0 : 0 < x0 - r0 := by rw [hx0]; linarith only [u0, l0]
  have p1 : 0 < x0 - r1 := by rw [hx0]; linarith only [u1, l1]
  have p2 : 0 < x0 - r2 := by rw [hx0]; linarith only [u2, l2]
  have p3 : 0 < x0 - r3 := by rw [hx0]; linarith only [u3, l3]
  have p4 : 0 < x0 - r4 := by rw [hx0]; linarith only [u4, l4]
  have p5 : 0 < x0 - r5 := by rw [hx0]; linarith only [u5, l5]
  have p6 : 0 < x0 - r6 := by rw [hx0]; linarith only [u6, l6]
  have p7 : 0 < x0 - r7 := by rw [hx0]; linarith only [u7, l7]
  have p8 : 0 < r8 - x0 := by rw [hx0]; linarith only [u8, l8]
  have p9 : 0 < r9 - x0 := by rw [hx0]; linarith only [u9, l9]
  have hP : ((x0 - r0) * (x0 - r1) * (x0 - r2) * (x0 - r3) * (x0 - r4) * (x0 - r5) * (x0 - r6) * (x0 - r7) * (x0 - r8) * (x0 - r9)) = (x0 - r0) * (x0 - r1) * (x0 - r2) * (x0 - r3) * (x0 - r4) * (x0 - r5) * (x0 - r6) * (x0 - r7) * (r8 - x0) * (r9 - x0) := by ring
  have hPpos : 0 < (x0 - r0) * (x0 - r1) * (x0 - r2) * (x0 - r3) * (x0 - r4) * (x0 - r5) * (x0 - r6) * (x0 - r7) * (x0 - r8) * (x0 - r9) := by
    rw [hP]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos p0 p1) p2) p3) p4) p5) p6) p7) p8) p9
  have hPle : (x0 - r0) * (x0 - r1) * (x0 - r2) * (x0 - r3) * (x0 - r4) * (x0 - r5) * (x0 - r6) * (x0 - r7) * (x0 - r8) * (x0 - r9) ≤ (598:ℝ) := by
    rw [hP]
    have h1 := chain (x0 - r0) (x0 - r1) (x0 - r2) (x0 - r3) (x0 - r4) (x0 - r5) (x0 - r6) (x0 - r7) (r8 - x0) (r9 - x0) ((-1946/10000:ℝ) - (-10746361/100000:ℝ)) ((-1946/10000:ℝ) - (-1985882/100000:ℝ)) ((-1946/10000:ℝ) - (-769198/100000:ℝ)) ((-1946/10000:ℝ) - (-384635/100000:ℝ)) ((-1946/10000:ℝ) - (-216368/100000:ℝ)) ((-1946/10000:ℝ) - (-128702/100000:ℝ)) ((-1946/10000:ℝ) - (-77209/100000:ℝ)) ((-1946/10000:ℝ) - (-48035/100000:ℝ)) ((-3568/100000:ℝ) - (-1946/10000:ℝ)) ((-1127/100000:ℝ) - (-1946/10000:ℝ)) p0 (by rw [hx0]; linarith only [u0, l0]) p1 (by rw [hx0]; linarith only [u1, l1]) p2 (by rw [hx0]; linarith only [u2, l2]) p3 (by rw [hx0]; linarith only [u3, l3]) p4 (by rw [hx0]; linarith only [u4, l4]) p5 (by rw [hx0]; linarith only [u5, l5]) p6 (by rw [hx0]; linarith only [u6, l6]) p7 (by rw [hx0]; linarith only [u7, l7]) p8 (by rw [hx0]; linarith only [u8, l8]) p9 (by rw [hx0]; linarith only [u9, l9])
    exact h1.trans Ubound
  generalize hPdef : (x0 - r0) * (x0 - r1) * (x0 - r2) * (x0 - r3) * (x0 - r4) * (x0 - r5) * (x0 - r6) * (x0 - r7) * (x0 - r8) * (x0 - r9) = P0 at *
  generalize hqdef : x0^2 + b * x0 + c = qx at *
  have hq0 : 0 < qx := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hPpos.le h
    linarith only [hQ, this]
  have hq1 : (2/10000:ℝ) < qx := by
    by_contra h
    push Not at h
    have := mul_le_mul hPle h hq0.le (by norm_num)
    linarith only [hQ, this]
  have hb1 : (38913/100000:ℝ) < b := by rw [hb]; linarith only [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9]
  have hb2 : b < 38923/100000 := by rw [hb]; linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9]
  intro x hx
  rw [hx0] at hqdef
  have h1 : -1/10000 ≤ -1946/10000 + b/2 := by linarith only [hb1]
  have h2 : -1946/10000 + b/2 ≤ 1/10000 := by linarith only [hb2]
  have hs : (-1946/10000 + b/2)^2 ≤ (1/10000)^2 := by nlinarith only [h1, h2]
  have he : qx = (-1946/10000 + b/2)^2 - (x + b/2)^2 := by
    rw [← hqdef]; linear_combination hx
  nlinarith only [he, hs, sq_nonneg (x + b/2), hq1]

lemma q_noroot : ∃ (r : Fin 10 → ℝ) (q : Polynomial ℝ), q.Monic ∧ q.natDegree = 2 ∧
    Q = (∏ i, (X - C (r i))) * q ∧ ∀ x, q.eval x ≠ 0 := by
  obtain ⟨r, q, hqm, hqd, hQ, hbd, hc, hev⟩ := struct
  refine ⟨r, q, hqm, hqd, hQ, ?_⟩
  have h0 := congrArg (Polynomial.eval (-1946/10000 : ℝ)) hQ
  rw [Polynomial.eval_mul, Polynomial.eval_prod, hev] at h0
  have h1 : (14960/100000:ℝ) < Q.eval (-1946/10000 : ℝ) := by
    rw [evalQ]; norm_num
  rw [h0] at h1
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  have hprod : ∏ j : Fin 10, ((-1946/10000:ℝ) - r j) = ((-1946/10000:ℝ) - r 0) * ((-1946/10000:ℝ) - r 1) * ((-1946/10000:ℝ) - r 2) * ((-1946/10000:ℝ) - r 3) * ((-1946/10000:ℝ) - r 4) * ((-1946/10000:ℝ) - r 5) * ((-1946/10000:ℝ) - r 6) * ((-1946/10000:ℝ) - r 7) * ((-1946/10000:ℝ) - r 8) * ((-1946/10000:ℝ) - r 9) := by
    simp [Fin.prod_univ_succ]; ring
  have hsum : ∑ j : Fin 10, r j = r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 := by
    simp [Fin.sum_univ_succ]; ring
  rw [hprod] at h1
  rw [hsum] at hc
  have := numeric (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (-1946/10000) (q.coeff 1) (q.coeff 0) rfl
    (by simpa [lo] using (hbd 0).1) (by simpa [hi] using (hbd 0).2)
    (by simpa [lo] using (hbd 1).1) (by simpa [hi] using (hbd 1).2)
    (by simpa [lo] using (hbd 2).1) (by simpa [hi] using (hbd 2).2)
    (by simpa [lo] using (hbd 3).1) (by simpa [hi] using (hbd 3).2)
    (by simpa [lo] using (hbd 4).1) (by simpa [hi] using (hbd 4).2)
    (by simpa [lo] using (hbd 5).1) (by simpa [hi] using (hbd 5).2)
    (by simpa [lo] using (hbd 6).1) (by simpa [hi] using (hbd 6).2)
    (by simpa [lo] using (hbd 7).1) (by simpa [hi] using (hbd 7).2)
    (by simpa [lo] using (hbd 8).1) (by simpa [hi] using (hbd 8).2)
    (by simpa [lo] using (hbd 9).1) (by simpa [hi] using (hbd 9).2)
    (by linarith) h1
  intro x
  rw [hev]
  exact this x

open Prove2MeAlexanderssonTransportation in
lemma cplx : nonrealMultiplicity (Q.map (algebraMap ℝ ℂ)) = 2 := by
  obtain ⟨r, q, hqm, hqd, hQ, hnr⟩ := q_noroot
  have hPm : (∏ i, (X - C (r i))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hP : ((∏ i, (X - C (r i))).map (algebraMap ℝ ℂ)) ≠ 0 := (hPm.map _).ne_zero
  have hq0 : q.map (algebraMap ℝ ℂ) ≠ 0 := (hqm.map _).ne_zero
  unfold nonrealMultiplicity
  rw [hQ, Polynomial.map_mul, roots_mul (mul_ne_zero hP hq0), Multiset.filter_add, Multiset.card_add]
  have e1 : Multiset.filter (fun z : ℂ => z.im ≠ 0) ((∏ i, (X - C (r i))).map (algebraMap ℝ ℂ)).roots = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz
    rw [mem_roots hP] at hz
    rw [Polynomial.map_prod] at hz
    simp only [IsRoot, eval_prod, eval_sub, eval_X, eval_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hz
    rw [Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    have : z = (algebraMap ℝ ℂ) (r i) := sub_eq_zero.1 hi
    rw [this]
    simp
  have e2 : Multiset.filter (fun z : ℂ => z.im ≠ 0) (q.map (algebraMap ℝ ℂ)).roots = (q.map (algebraMap ℝ ℂ)).roots := by
    rw [Multiset.filter_eq_self]
    intro z hz
    rw [mem_roots hq0] at hz
    intro him
    have hz' : z = ((z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hz'] at hz
    have h3 : (q.map (algebraMap ℝ ℂ)).eval ((z.re : ℝ) : ℂ) = (algebraMap ℝ ℂ) (q.eval z.re) := by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) z.re
    have h4 : (q.map (algebraMap ℝ ℂ)).eval ((z.re : ℝ) : ℂ) = 0 := hz
    rw [h3] at h4
    exact hnr z.re ((map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).1 h4)
  rw [e1, e2, Multiset.card_zero, zero_add, IsAlgClosed.card_roots_eq_natDegree,
    Polynomial.natDegree_map, hqd]

end Alx

namespace Prove2MeAlexanderssonTransportation

lemma Qc_eq : Qc = Alx.Q.map (algebraMap ℝ ℂ) := by
  have t0 : tbl 0 = 1 := by decide +kernel
  have t1 : tbl 1 = 132 := by decide +kernel
  have t2 : tbl 2 = 4356 := by decide +kernel
  have t3 : tbl 3 = 48400 := by decide +kernel
  have t4 : tbl 4 = 245025 := by decide +kernel
  have t5 : tbl 5 = 627264 := by decide +kernel
  have t6 : tbl 6 = 853776 := by decide +kernel
  have t7 : tbl 7 = 627264 := by decide +kernel
  have t8 : tbl 8 = 245025 := by decide +kernel
  have t9 : tbl 9 = 48400 := by decide +kernel
  have t10 : tbl 10 = 4356 := by decide +kernel
  have t11 : tbl 11 = 144 := by decide +kernel
  have t12 : tbl 12 = 1 := by decide +kernel
  unfold Qc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  unfold Alx.Q
  simp
  ring

end Prove2MeAlexanderssonTransportation


theorem solution : Prove2MeAlexanderssonTransportation.nonrealMultiplicity
    (Prove2MeAlexanderssonTransportation.hStar 12) = 2 := by
  rw [Prove2MeAlexanderssonTransportation.hStar_eq, Prove2MeAlexanderssonTransportation.Qc_eq]
  exact Alx.cplx
