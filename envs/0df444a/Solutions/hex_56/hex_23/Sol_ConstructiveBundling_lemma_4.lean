-- Prove2me | solution 1 for ConstructiveBundling.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:03.524192+00:00
-- url     : https://prove2.me/submissions/ad9b8eee-506b-45f8-b535-61bcc00cb936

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

private lemma bothBeat {b c d : Bundle n} (hbc : c ≠ b) (hdc : c ≠ d)
    (hsc : ∀ a ∈ stdSimplex ℝ (Bundle n), SingleCrossingOn
      (fun t => virtualValue L H f v c t - lotteryVirtualValue L H f v a t) (typeSpace L H))
    (hl : virtualValue L H f v c L ≤ virtualValue L H f v b L)
    (hh : virtualValue L H f v c H ≤ virtualValue L H f v d H)
    {t : ℝ} (ht : t ∈ typeSpace L H)
    (hb : virtualValue L H f v c t ≤ virtualValue L H f v b t)
    (hd : virtualValue L H f v c t ≤ virtualValue L H f v d t) :
    VeryWeaklyDominatedBy L H f v {b, d} (pointMass c) := by
  let F := virtualValue L H f v
  let A := F b L - F c L
  let B := F c H - F b H
  let C := F c L - F d L
  let D := F d H - F c H
  have ha : 0 ≤ A := sub_nonneg.mpr hl
  have hd' : 0 ≤ D := sub_nonneg.mpr hh
  by_cases hB : F c H ≤ F b H
  · apply pairMix hbc hdc 1 0 zero_le_one le_rfl (by norm_num)
    have h := hsc _ (pm b)
    simp only [pmV] at h
    intro s hs
    simpa using ends h hl hB hs
  by_cases hC : F c L ≤ F d L
  · apply pairMix hbc hdc 0 1 le_rfl zero_le_one (by norm_num)
    have h := hsc _ (pm d)
    simp only [pmV] at h
    intro s hs
    simpa using ends h hC hh hs
  have hbp : 0 < B := sub_pos.mpr (lt_of_not_ge hB)
  have hcp : 0 < C := sub_pos.mpr (lt_of_not_ge hC)
  let p := (C + D) / (A + B + (C + D))
  let q := (A + B) / (A + B + (C + D))
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have he : p + q = 1 := by unfold p q; field_simp <;> ring
  have heq : p * (A + B) = q * (C + D) := by unfold p q; ring
  let G := fun s => p * F b s + q * F d s
  have eq : F c L - G L = F c H - G H := by
    dsimp only [G]
    dsimp only [A, B, C, D] at heq
    linarith only [heq, congrArg (fun r => r * F c L) he, congrArg (fun r => r * F c H) he]
  have hsc' := hsc _ (convex_stdSimplex ℝ _ (pm b) (pm d) hp hq he)
  simp only [mixV, pmV] at hsc'
  change SingleCrossingOn (fun s => F c s - G s) _ at hsc'
  have hmid : F c t ≤ G t := by
    dsimp only [G, F]
    linarith only [mul_le_mul_of_nonneg_left hb hp, mul_le_mul_of_nonneg_left hd hq,
      congrArg (fun r => r * virtualValue L H f v c t) he]
  have hleft : F c L ≤ G L := by
    apply signLe.mp
    rcases hsc' with h | h
    · exact le_trans (h (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1) (signLe.mpr hmid)
    · rw [eq]
      exact le_trans (h ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2) (signLe.mpr hmid)
  apply pairMix hbc hdc p q hp hq he
  exact fun s hs => ends hsc' hleft (by linarith only [eq, hleft]) hs

private lemma incSign {g : ℝ → ℝ} (h : SingleCrossingOn g (typeSpace L H))
    (hlo : g L < 0) (hhi : 0 < g H) (hle : L ≤ H) :
    MonotoneOn (fun t => Real.sign (g t)) (typeSpace L H) := by
  rcases h with h | h
  · exact h
  · have he := h (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    dsimp only at he
    rw [Real.sign_of_neg hlo, Real.sign_of_pos hhi] at he
    norm_num at he

private lemma signGe {a b : ℝ} : 0 ≤ Real.sign (a - b) ↔ b ≤ a := by
  constructor
  · intro h
    by_contra! h'
    rw [Real.sign_of_neg (sub_neg.mpr h')] at h
    norm_num at h
  · intro h
    simpa using signMono (sub_nonneg.mpr h)

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (b b' b'' : Bundle n)
    (hlo1 : virtualValue tlo thi f v b tlo < virtualValue tlo thi f v b' tlo)
    (hlo2 : virtualValue tlo thi f v b' tlo < virtualValue tlo thi f v b'' tlo)
    (hhi1 : virtualValue tlo thi f v b' thi < virtualValue tlo thi f v b thi)
    (hhi2 : virtualValue tlo thi f v b'' thi < virtualValue tlo thi f v b' thi)
    (t1 t2 : ℝ)
    (ht1 : IsLeast {t | t ∈ (typeSpace tlo thi) ∧ virtualValue tlo thi f v b t = virtualValue tlo thi f v b' t} t1)
    (ht2 : IsGreatest {t | t ∈ (typeSpace tlo thi) ∧ virtualValue tlo thi f v b' t = virtualValue tlo thi f v b'' t} t2) :
    VeryWeaklyDominatedBy tlo thi f v {b, b''} (pointMass b') ↔ t1 ≤ t2 := by
  have hbc : b' ≠ b := by rintro rfl; exact lt_irrefl _ hlo1
  have hdc : b' ≠ b'' := by rintro rfl; exact lt_irrefl _ hlo2
  have hbd : b ≠ b'' := by rintro rfl; exact (not_lt.mpr hlo1.le) hlo2
  have hs := bundleSC hA2 b _ (pm b')
  have hs' := bundleSC hA2 b' _ (pm b'')
  simp only [pmV] at hs hs'
  have hm := incSign hs (sub_neg.mpr hlo1) (sub_pos.mpr hhi1) hS.1.1.le
  have hn := incSign hs' (sub_neg.mpr hlo2) (sub_pos.mpr hhi2) hS.1.1.le
  obtain ⟨⟨ht1', he1⟩, hmin⟩ := ht1
  obtain ⟨⟨ht2', he2⟩, hmax⟩ := ht2
  constructor
  · rintro ⟨a, ha, hsupp, _, hv⟩
    by_contra! h
    obtain ⟨s, hs2, hs1⟩ := exists_between h
    have hst : s ∈ typeSpace tlo thi := ⟨ht2'.1.trans hs2.le, hs1.le.trans ht1'.2⟩
    have hp := hm hst ht1' hs1.le
    have hq := hn ht2' hst hs2.le
    simp only [he1, he2, sub_self, Real.sign_zero] at hp hq
    have hlt : virtualValue tlo thi f v b s < virtualValue tlo thi f v b' s :=
      lt_of_le_of_ne (signLe.mp hp) (fun h => not_le.mpr hs1 (hmin ⟨hst, h⟩))
    have hlt' : virtualValue tlo thi f v b'' s < virtualValue tlo thi f v b' s :=
      lt_of_le_of_ne (signGe.mp hq) (fun h => not_le.mpr hs2 (hmax ⟨hst, h.symm⟩))
    obtain ⟨he, hv'⟩ := pairSupport (L := tlo) (H := thi) (f := f) (v := v) hbd ha hsupp
    specialize hv s hst
    rw [pmV, hv'] at hv
    have hmax' := max_lt hlt hlt'
    have hA := mul_le_mul_of_nonneg_left (le_max_left (virtualValue tlo thi f v b s) (virtualValue tlo thi f v b'' s)) (ha.1 b)
    have hB := mul_le_mul_of_nonneg_left (le_max_right (virtualValue tlo thi f v b s) (virtualValue tlo thi f v b'' s)) (ha.1 b'')
    have hsum := add_le_add hA hB
    rw [← add_mul, he, one_mul] at hsum
    exact (not_lt.mpr hv) (hsum.trans_lt hmax')
  · intro h
    have hp := hn ht1' ht2' h
    simp only [he2, sub_self, Real.sign_zero] at hp
    rw [Finset.pair_comm]
    exact bothBeat hdc hbc (bundleSC hA2 b') hlo2.le hhi1.le ht1' (signLe.mp hp) he1.ge
