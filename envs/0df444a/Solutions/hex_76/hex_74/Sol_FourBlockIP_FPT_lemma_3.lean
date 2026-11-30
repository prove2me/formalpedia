-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:13:32.507094+00:00
-- url     : https://prove2.me/submissions/499cdd54-b3d1-4ee0-8b11-d98347808c1e

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace FourBlockIP.FPT.L3Aux

open FourBlockIP.FPT

theorem castVec_sub {n : ℕ} (a b : Fin n → ℤ) : castVec (a - b) = castVec a - castVec b := by
  funext j; simp [castVec]

theorem castVec_add {n : ℕ} (a b : Fin n → ℤ) : castVec (a + b) = castVec a + castVec b := by
  funext j; simp [castVec]

theorem castVec_zsmul {n : ℕ} (k : ℤ) (a : Fin n → ℤ) :
    castVec (k • a) = (k : ℝ) • castVec a := by
  funext j; simp [castVec]

theorem castVec_injective {n : ℕ} : Function.Injective (castVec : (Fin n → ℤ) → (Fin n → ℝ)) := by
  intro a b h; funext j; have := congrFun h j; simpa [castVec] using this

/-- A nonnegative combination with total weight `k > 0` of points of a convex set `P`
lies in `k • P`. -/
theorem comb_mem_smul {n : ℕ} {ι : Type*} [Fintype ι] {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    {k : ℝ} (hk : 0 < k) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = k)
    (z : ι → (Fin n → ℝ)) (hz : ∀ i, z i ∈ P) : ∑ i, μ i • z i ∈ k • P := by
  refine ⟨∑ i, (μ i / k) • z i, ?_, ?_⟩
  · apply hP.sum_mem
    · intro i _; exact div_nonneg (hμ i) hk.le
    · rw [← Finset.sum_div, hs, div_self hk.ne']
    · intro i _; exact hz i
  · simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_cancel₀ _ hk.ne']

/-- Scaling by a nonzero scalar maps extreme points to extreme points. -/
theorem smul_mem_extremePoints {n : ℕ} {P : Set (Fin n → ℝ)} {k : ℝ} (hk : k ≠ 0)
    {v : Fin n → ℝ} (hv : v ∈ P.extremePoints ℝ) : k • v ∈ (k • P).extremePoints ℝ := by
  rw [mem_extremePoints] at hv ⊢
  refine ⟨Set.smul_mem_smul_set hv.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
  have : v ∈ openSegment ℝ a b := by
    obtain ⟨s, t, hs, ht, hst, he⟩ := hseg
    refine ⟨s, t, hs, ht, hst, ?_⟩
    have h2 : k • (s • a + t • b) = k • v := by
      rw [← he, smul_add, smul_comm k s, smul_comm k t]
    exact smul_right_injective _ hk h2
  obtain ⟨h1, h2⟩ := hv.2 a ha b hb this
  exact ⟨by rw [h1], by rw [h2]⟩

/-- An integral polytope is the convex hull of its extreme points, all of which are lattice
points. -/
theorem integralPolytope_ext {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IntegralPolytope P) :
    P.extremePoints ℝ ⊆ castVec '' (Set.univ : Set (Fin n → ℤ)) ∧
      P = convexHull ℝ (P.extremePoints ℝ) ∧ Convex ℝ P := by
  obtain ⟨V, rfl⟩ := hP
  have hfin : (castVec '' (V : Set (Fin n → ℤ))).Finite := (V.finite_toSet).image _
  have hsub : (convexHull ℝ (castVec '' (V : Set (Fin n → ℤ)))).extremePoints ℝ ⊆
      castVec '' (V : Set (Fin n → ℤ)) := extremePoints_convexHull_subset
  refine ⟨fun y hy => ?_, ?_, convex_convexHull ℝ _⟩
  · obtain ⟨a, _, rfl⟩ := hsub hy; exact ⟨a, trivial, rfl⟩
  · have hc : IsCompact (convexHull ℝ (castVec '' (V : Set (Fin n → ℤ)))) :=
      hfin.isCompact_convexHull (𝕜 := ℝ)
    have hEfin := hfin.subset hsub
    have := closure_convexHull_extremePoints hc (convex_convexHull ℝ _)
    rw [(hEfin.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at this
    exact this.symm

end FourBlockIP.FPT.L3Aux

open FourBlockIP.FPT FourBlockIP.FPT.L3Aux

theorem solution {n : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) (x : Fin n → ℤ)
    (hP : IntegralPolytope P) (hd : 2 * affDim P ≤ k)
    (hx : castVec x ∈ (k : ℝ) • P)
    (hnv : ¬ IsVertex (castVec x) ((k : ℝ) • P)) :
    ∃ p : Fin n → ℤ, p ≠ 0 ∧ castVec (x-p) ∈ (k : ℝ) • P ∧
      castVec (x+p) ∈ (k : ℝ) • P := by
  classical
  obtain ⟨hEint, hPE, hPc⟩ := integralPolytope_ext hP
  -- k = 0 is vacuous
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · exfalso; apply hnv
    subst hk0
    obtain ⟨y, hy, hxy⟩ := hx
    have hset : ((0:ℕ):ℝ) • P = {castVec x} := by
      ext w; constructor
      · rintro ⟨y', _, rfl⟩; simp only [Set.mem_singleton_iff]; rw [← hxy]; simp
      · intro hw; rw [Set.mem_singleton_iff] at hw; rw [hw]; exact ⟨y, hy, hxy⟩
    unfold IsVertex; rw [hset, extremePoints_singleton]; rfl
  have hk : (0:ℝ) < k := by exact_mod_cast hkpos
  obtain ⟨y, hyP, hxy⟩ := hx
  rw [hPE] at hyP
  obtain ⟨ι, _, z, w, hzE, hzai, hwpos, hwsum, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hyP
  have hzP : ∀ i, z i ∈ P := fun i => (extremePoints_subset (hzE ⟨i, rfl⟩))
  have hzExt : ∀ i, z i ∈ P.extremePoints ℝ := fun i => hzE ⟨i, rfl⟩
  have hzint : ∀ i, ∃ a : Fin n → ℤ, castVec a = z i := fun i => by
    obtain ⟨a, _, ha⟩ := hEint (hzExt i); exact ⟨a, ha⟩
  choose a ha using hzint
  set lam : ι → ℝ := fun i => (k:ℝ) * w i with hlam
  have hlampos : ∀ i, 0 < lam i := fun i => mul_pos hk (hwpos i)
  have hlamsum : ∑ i, lam i = k := by simp [hlam, ← Finset.mul_sum, hwsum]
  have hxlam : castVec x = ∑ i, lam i • z i := by
    rw [← hxy]; show (k:ℝ) • y = _
    rw [← hwz, Finset.smul_sum]; simp [hlam, smul_smul]
  -- dimension bound
  have hcard : Fintype.card ι ≤ affDim P + 1 := by
    have hne : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hwsum
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
      ⟨Fintype.card ι - 1, by have := Fintype.card_pos (α := ι); omega⟩
    have h1 := (affineIndependent_iff_le_finrank_vectorSpan ℝ z hm).1 hzai
    have h2 : vectorSpan ℝ (Set.range z) ≤ vectorSpan ℝ P :=
      vectorSpan_mono ℝ (fun _ ⟨i, hi⟩ => hi ▸ hzP i)
    have h3 := Submodule.finrank_mono h2
    unfold affDim; omega
  have memk : ∀ μ : ι → ℝ, (∀ i, 0 ≤ μ i) → ∑ i, μ i = k → ∑ i, μ i • z i ∈ (k:ℝ) • P :=
    fun μ hμ hs => comb_mem_smul hPc hk μ hμ hs z hzP
  by_cases htwo : ∃ i1 i2, i1 ≠ i2 ∧ 1 ≤ lam i1 ∧ 1 ≤ lam i2
  · obtain ⟨i1, i2, hne, h1, h2⟩ := htwo
    refine ⟨a i1 - a i2, ?_, ?_, ?_⟩
    · intro h0
      have : a i1 = a i2 := sub_eq_zero.1 h0
      have : z i1 = z i2 := by rw [← ha, ← ha, this]
      exact hne (hzai.injective this)
    · let μ : ι → ℝ := fun i => lam i - (if i = i1 then 1 else 0) + (if i = i2 then 1 else 0)
      have hμ : ∀ i, 0 ≤ μ i := by
        intro i; simp only [μ]; by_cases h : i = i1
        · subst h; simp [hne]; linarith
        · simp [h]; split_ifs <;> linarith [hlampos i]
      have hs : ∑ i, μ i = k := by
        simp only [μ, Finset.sum_add_distrib, Finset.sum_sub_distrib, hlamsum]; simp
      have heq : castVec (x - (a i1 - a i2)) = ∑ i, μ i • z i := by
        rw [castVec_sub, castVec_sub, ha, ha, hxlam]
        simp only [μ, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
          one_smul, zero_smul]
        simp; abel
      rw [heq]; exact memk μ hμ hs
    · let μ : ι → ℝ := fun i => lam i + (if i = i1 then 1 else 0) - (if i = i2 then 1 else 0)
      have hμ : ∀ i, 0 ≤ μ i := by
        intro i; simp only [μ]; by_cases h : i = i2
        · subst h; simp [Ne.symm hne]; linarith
        · simp [h]; split_ifs <;> linarith [hlampos i]
      have hs : ∑ i, μ i = k := by
        simp only [μ, Finset.sum_add_distrib, Finset.sum_sub_distrib, hlamsum]; simp
      have heq : castVec (x + (a i1 - a i2)) = ∑ i, μ i • z i := by
        rw [castVec_add, castVec_sub, ha, ha, hxlam]
        simp only [μ, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
          one_smul, zero_smul]
        simp; abel
      rw [heq]; exact memk μ hμ hs
  · push Not at htwo
    -- there is an index with lam ≥ 1
    have hex : ∃ i0, 1 ≤ lam i0 := by
      by_contra hno; push Not at hno
      have hlt : ∑ i, lam i < ∑ _i : ι, (1:ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty
        · by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
          simp at hwsum
        · intro i _; exact hno i
      rw [hlamsum] at hlt; simp at hlt
      have : k < affDim P + 1 := by
        have : (k:ℝ) < (affDim P + 1 : ℕ) := by
          push_cast; linarith [(by exact_mod_cast hcard : (Fintype.card ι : ℝ) ≤ affDim P + 1)]
        exact_mod_cast this
      omega
    obtain ⟨i0, hi0⟩ := hex
    have hothers : ∀ i, i ≠ i0 → lam i < 1 := by
      intro i hi; by_contra h; push Not at h; exact absurd hi0 (not_le.2 (htwo i i0 hi h))
    -- lower bound on lam i0
    have hsum_others : ∑ i ∈ Finset.univ.erase i0, lam i ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      calc ∑ i ∈ Finset.univ.erase i0, lam i ≤ ∑ _i ∈ Finset.univ.erase i0, (1:ℝ) :=
            Finset.sum_le_sum fun i hi => (hothers i (Finset.ne_of_mem_erase hi)).le
        _ = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i0)]
    have hsplit : ∑ i, lam i = lam i0 + ∑ i ∈ Finset.univ.erase i0, lam i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hcardpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i0⟩
    have hbig : (k:ℝ) - affDim P ≤ lam i0 := by
      have : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ affDim P := by exact_mod_cast (by omega)
      linarith
    refine ⟨x - (k:ℤ) • a i0, ?_, ?_, ?_⟩
    · intro h0
      apply hnv
      have : x = (k:ℤ) • a i0 := sub_eq_zero.1 h0
      unfold IsVertex
      rw [this, castVec_zsmul, ha]
      have := smul_mem_extremePoints (k := (k:ℝ)) hk.ne' (hzExt i0)
      simpa using this
    · have : x - (x - (k:ℤ) • a i0) = (k:ℤ) • a i0 := by abel
      rw [this, castVec_zsmul, ha]
      simp only [Int.cast_natCast]
      exact Set.smul_mem_smul_set (hzP i0)
    · let μ : ι → ℝ := fun i => 2 * lam i - (if i = i0 then (k:ℝ) else 0)
      have hμ : ∀ i, 0 ≤ μ i := by
        intro i; simp only [μ]; by_cases h : i = i0
        · subst h; simp
          have : (2 * affDim P : ℝ) ≤ k := by exact_mod_cast hd
          linarith
        · simp [h]; linarith [hlampos i]
      have hs : ∑ i, μ i = k := by
        simp only [μ, Finset.sum_sub_distrib, ← Finset.mul_sum, hlamsum]; simp; ring
      have heq : castVec (x + (x - (k:ℤ) • a i0)) = ∑ i, μ i • z i := by
        rw [castVec_add, castVec_sub, castVec_zsmul, ha, hxlam]
        simp only [μ, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, mul_smul]
        simp [two_smul, Finset.sum_add_distrib]; abel
      rw [heq]; exact memk μ hμ hs
