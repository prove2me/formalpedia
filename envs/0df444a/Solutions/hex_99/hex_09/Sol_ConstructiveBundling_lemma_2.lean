-- Prove2me | solution 1 for ConstructiveBundling.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:58:59.26767+00:00
-- url     : https://prove2.me/submissions/88a085a2-0d1b-4972-9f0d-598ce013786a

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma pm (b : Bundle n) : pointMass b ∈ stdSimplex ℝ (Bundle n) := by
  constructor
  · intro i
    simp only [pointMass]
    split <;> norm_num
  · simp [pointMass]

@[simp] private lemma pmV (b : Bundle n) (t : ℝ) :
    lotteryVirtualValue L H f v (pointMass b) t = virtualValue L H f v b t := by
  simp [lotteryVirtualValue, pointMass]

private lemma mixV (a d : Bundle n → ℝ) (p q t : ℝ) :
    lotteryVirtualValue L H f v (p • a + q • d) t =
      p * lotteryVirtualValue L H f v a t + q * lotteryVirtualValue L H f v d t := by
  simp [lotteryVirtualValue, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private lemma signMono : Monotone Real.sign := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy]
    · norm_num
    · rw [Real.sign_of_pos hy]; norm_num
  · rcases h.eq_or_lt with rfl | hy
    · exact le_rfl
    · rw [Real.sign_of_pos hy]; norm_num
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (hx.trans_le h)]

private lemma signLe {a b : ℝ} : Real.sign (a - b) ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! h'
    rw [Real.sign_of_pos (sub_pos.mpr h')] at h
    norm_num at h
  · intro h
    simpa using signMono (sub_nonpos.mpr h)

private lemma ends {a b : ℝ → ℝ} (h : SingleCrossingOn (fun t => a t - b t) (typeSpace L H))
    (hl : a L ≤ b L) (hh : a H ≤ b H) {t : ℝ} (ht : t ∈ typeSpace L H) : a t ≤ b t := by
  apply signLe.mp
  rcases h with h | h
  · exact (h ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2).trans (signLe.mpr hh)
  · exact (h (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans (signLe.mpr hl)

private lemma bundleSC (h : Assumption2 L H f v) (b : Bundle n)
    (a : Bundle n → ℝ) (ha : a ∈ stdSimplex ℝ (Bundle n)) :
    SingleCrossingOn (fun t => virtualValue L H f v b t - lotteryVirtualValue L H f v a t)
      (typeSpace L H) := by
  simpa only [pmV] using h _ (pm b) _ ha

private lemma pairMix {b c d : Bundle n} (hbc : c ≠ b) (hdc : c ≠ d)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (h : ∀ t ∈ typeSpace L H, virtualValue L H f v c t ≤
      p * virtualValue L H f v b t + q * virtualValue L H f v d t) :
    VeryWeaklyDominatedBy L H f v {b, d} (pointMass c) := by
  refine ⟨_, convex_stdSimplex ℝ _ (pm b) (pm d) hp hq hs, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [pointMass, hi.1, hi.2]
  · intro he
    have hh := congrFun he c
    simp [pointMass, hbc, hdc] at hh
  · intro t ht
    simpa only [pmV, mixV] using h t ht

private lemma pairSupport {b d : Bundle n} (hbd : b ≠ d)
    {a : Bundle n → ℝ} (ha : a ∈ stdSimplex ℝ (Bundle n))
    (hs : ∀ i ∉ ({b, d} : Finset (Bundle n)), a i = 0) :
    a b + a d = 1 ∧ ∀ t, lotteryVirtualValue L H f v a t =
      a b * virtualValue L H f v b t + a d * virtualValue L H f v d t := by
  constructor
  · have he := Finset.sum_subset (Finset.subset_univ ({b, d} : Finset (Bundle n)))
      (f := a) (fun i _ hi => hs i hi)
    simpa [hbd, ha.2] using he
  · intro t
    unfold lotteryVirtualValue
    rw [← Finset.sum_subset (Finset.subset_univ ({b, d} : Finset (Bundle n)))
      (fun i _ hi => by rw [hs i hi, zero_mul])]
    simp [hbd]

private lemma chord {a c d e : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    -a / -c ≤ d / e ↔ ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ p * a ≤ q * c ∧ q * e ≤ p * d := by
  rw [neg_div_neg_eq, div_le_div_iff₀ hc he]
  constructor
  · intro h
    have hpos := add_pos ha hc
    refine ⟨c / (a + c), a / (a + c), by positivity, by positivity, ?_, ?_, ?_⟩
    · field_simp <;> ring
    · field_simp <;> linarith
    · field_simp <;> linarith
  · rintro ⟨p, q, hp, hq, hpq, hl, hh⟩
    have hp' : 0 < p := by
      by_contra! h
      have : p = 0 := by linarith
      have : q = 1 := by linarith
      nlinarith
    apply le_of_mul_le_mul_left _ hp'
    linarith only [mul_le_mul_of_nonneg_right hl he.le, mul_le_mul_of_nonneg_right hh hc.le]

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (b b' b'' : Bundle n)
    (hlo1 : virtualValue tlo thi f v b tlo < virtualValue tlo thi f v b' tlo)
    (hlo2 : virtualValue tlo thi f v b' tlo < virtualValue tlo thi f v b'' tlo)
    (hhi1 : virtualValue tlo thi f v b' thi < virtualValue tlo thi f v b thi)
    (hhi2 : virtualValue tlo thi f v b'' thi < virtualValue tlo thi f v b' thi) :
    VeryWeaklyDominatedBy tlo thi f v {b, b''} (pointMass b') ↔
      (virtualValue tlo thi f v b tlo - virtualValue tlo thi f v b' tlo) /
          (virtualValue tlo thi f v b' tlo - virtualValue tlo thi f v b'' tlo) ≤
        (virtualValue tlo thi f v b thi - virtualValue tlo thi f v b' thi) /
          (virtualValue tlo thi f v b' thi - virtualValue tlo thi f v b'' thi) := by
  have hbc : b' ≠ b := by rintro rfl; exact lt_irrefl _ hlo1
  have hdc : b' ≠ b'' := by rintro rfl; exact lt_irrefl _ hlo2
  have hbd : b ≠ b'' := by rintro rfl; exact (not_lt.mpr hlo1.le) hlo2
  have hl : tlo ∈ typeSpace tlo thi := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : thi ∈ typeSpace tlo thi := Set.right_mem_Icc.mpr hS.1.1.le
  have hch := chord (sub_pos.mpr hlo1) (sub_pos.mpr hlo2) (sub_pos.mpr hhi1) (sub_pos.mpr hhi2)
  rw [neg_sub, neg_sub] at hch
  rw [hch]
  constructor
  · rintro ⟨a, ha, hs, _, hv⟩
    obtain ⟨he, hv'⟩ := pairSupport (L := tlo) (H := thi) (f := f) (v := v) hbd ha hs
    simp only [pmV, hv'] at hv
    refine ⟨a b, a b'', ha.1 _, ha.1 _, he, ?_, ?_⟩
    · linarith only [hv tlo hl, congrArg (fun x => x * virtualValue tlo thi f v b' tlo) he]
    · linarith only [hv thi hh, congrArg (fun x => x * virtualValue tlo thi f v b' thi) he]
  · rintro ⟨p, q, hp, hq, he, hlo, hhi⟩
    apply pairMix hbc hdc p q hp hq he
    have hsc := bundleSC hA2 b' _ (convex_stdSimplex ℝ _ (pm b) (pm b'') hp hq he)
    simp only [mixV, pmV] at hsc
    intro t ht
    refine ends hsc ?_ ?_ ht
    · linarith only [hlo, congrArg (fun x => x * virtualValue tlo thi f v b' tlo) he]
    · linarith only [hhi, congrArg (fun x => x * virtualValue tlo thi f v b' thi) he]
