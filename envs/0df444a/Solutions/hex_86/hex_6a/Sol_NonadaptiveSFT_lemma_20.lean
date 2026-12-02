-- Prove2me | solution 1 for NonadaptiveSFT.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:04:15.64757+00:00
-- url     : https://prove2.me/submissions/f2ed1508-df01-419f-aac6-02810695689a

import Mathlib
import Definitions.hex_76.hex_e0.Def_NonadaptiveSFT_Subgroups
import Definitions.hex_14.hex_4f.Def_NonadaptiveSFT_Fourier
import Definitions.hex_ea.hex_15.Def_NonadaptiveSFT_Recovery

section
namespace NonadaptiveSFT.Dev.Prop8

open NonadaptiveSFT

noncomputable def psi {a : ℕ} (x : ZMod (2 ^ a)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (2 : ℂ) ^ a)

lemma chi_eq_psi {a d : ℕ} (f t : G a d) : chi f t = psi (pair f t) := rfl

lemma psi_zero {a : ℕ} : psi (0 : ZMod (2 ^ a)) = 1 := by
  simp [psi]

lemma exp_mod (n m : ℕ) (hn : (n : ℂ) ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ)) := by
  have hm : (m : ℂ) = n * ((m / n : ℕ) : ℂ) + ((m % n : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod m n).symm
  have : 2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) =
      2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ) +
        ((m / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hm]; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma psi_add {a : ℕ} (x y : ZMod (2 ^ a)) : psi (x + y) = psi x * psi y := by
  unfold psi
  rw [← Complex.exp_add, ZMod.val_add]
  have hn : (((2 ^ a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ two_ne_zero
  have : 2 * Real.pi * Complex.I * (x.val : ℂ) / (2 : ℂ) ^ a +
      2 * Real.pi * Complex.I * (y.val : ℂ) / (2 : ℂ) ^ a =
      2 * Real.pi * Complex.I * ((x.val + y.val : ℕ) : ℂ) / ((2 ^ a : ℕ) : ℂ) := by
    push_cast; ring
  rw [this, exp_mod _ _ hn]
  push_cast; rfl

lemma psi_neg_conj {a : ℕ} (x : ZMod (2 ^ a)) : (starRingEnd ℂ) (psi x) = psi (-x) := by
  have h1 : psi x * psi (-x) = 1 := by rw [← psi_add]; simp [psi_zero]
  have h2 : psi x * (starRingEnd ℂ) (psi x) = 1 := by
    unfold psi
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((x.val : ℂ)) / (2 : ℂ) ^ a) =
        -(2 * Real.pi * Complex.I * ((x.val : ℂ)) / (2 : ℂ) ^ a) := by
      simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast]
      ring
    rw [this]; simp
  have hne : psi x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma psi_eq_one {a : ℕ} (x : ZMod (2 ^ a)) : psi x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold psi at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hn : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have : (x.val : ℂ) = (k : ℂ) * (2 : ℂ) ^ a := by
      have h' : 2 * Real.pi * Complex.I * (x.val : ℂ) =
          k * (2 * Real.pi * Complex.I) * (2 : ℂ) ^ a := by
        rw [← hk]; field_simp
      apply mul_left_cancel₀ hpi
      linear_combination h'
    have h2 : (x.val : ℤ) = k * 2 ^ a := by exact_mod_cast this
    have hlt : x.val < 2 ^ a := ZMod.val_lt x
    have hk0 : 0 ≤ k := by
      by_contra hneg
      push_neg at hneg
      have : k * 2 ^ a < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      have : (0:ℤ) ≤ x.val := by positivity
      linarith
    have hk1 : k < 1 := by
      by_contra hge
      push_neg at hge
      have : (2:ℤ) ^ a ≤ k * 2 ^ a := by nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) a]
      have : (x.val : ℤ) < 2 ^ a := by exact_mod_cast hlt
      linarith
    have : k = 0 := by omega
    subst this
    have h3 : (x.val : ℤ) = 0 := by rw [h2]; simp
    exact (ZMod.val_eq_zero x).mp (by exact_mod_cast h3)
  · rintro rfl; exact psi_zero

lemma pair_add_left {a d : ℕ} (f g t : G a d) : pair (f + g) t = pair f t + pair g t := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma pair_add_right {a d : ℕ} (f s t : G a d) : pair f (s + t) = pair f s + pair f t := by
  simp [pair, mul_add, Finset.sum_add_distrib]

lemma pair_neg_right {a d : ℕ} (f t : G a d) : pair f (-t) = - pair f t := by
  simp [pair]

lemma pair_zero_left {a d : ℕ} (t : G a d) : pair (0 : G a d) t = 0 := by
  simp [pair]

lemma chi_add_left {a d : ℕ} (f g t : G a d) : chi (f + g) t = chi f t * chi g t := by
  simp only [chi_eq_psi, pair_add_left, psi_add]

lemma chi_add_right {a d : ℕ} (f s t : G a d) : chi f (s + t) = chi f s * chi f t := by
  simp only [chi_eq_psi, pair_add_right, psi_add]

lemma chi_conj {a d : ℕ} (f t : G a d) : (starRingEnd ℂ) (chi f t) = chi f (-t) := by
  simp only [chi_eq_psi, pair_neg_right, psi_neg_conj]

lemma chi_zero_left {a d : ℕ} (t : G a d) : chi (0 : G a d) t = 1 := by
  simp [chi_eq_psi, pair_zero_left, psi_zero]

lemma chi_nontrivial {a d : ℕ} (h : G a d) (hh : h ≠ 0) : ∃ u : G a d, chi h u ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
    by_contra hc; push_neg at hc; exact hh (funext hc)
  refine ⟨Pi.single i 1, ?_⟩
  rw [chi_eq_psi, Ne, psi_eq_one]
  simpa [pair, Pi.single_apply] using hi

lemma sum_chi_univ {a d : ℕ} (h : G a d) :
    ∑ u : G a d, chi h u = if h = 0 then ((2 : ℂ) ^ (a * d)) else 0 := by
  classical
  split_ifs with hh
  · subst hh
    simp only [chi_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [Fintype.card_fun, ZMod.card, pow_mul]
  · obtain ⟨u0, hu0⟩ := chi_nontrivial h hh
    have hS : ∑ u : G a d, chi h u = chi h u0 * ∑ u : G a d, chi h u := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft u0) _ _ (fun u => by
        simp [chi_add_right])).symm
    have : (1 - chi h u0) * ∑ u : G a d, chi h u = 0 := by linear_combination hS
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h').symm hu0
    · exact h'

end NonadaptiveSFT.Dev.Prop8

namespace NonadaptiveSFT

end NonadaptiveSFT
end

section
open MeasureTheory ProbabilityTheory

namespace NonadaptiveSFT.Dev.Lemma5

/-- the number of elements of the sorted list satisfying a predicate -/
lemma median_dev {r : ℕ} (hr : Odd r) (z : Fin r → ℝ) (c w : ℝ)
    (h : w ≤ |NonadaptiveSFT.median z - c|) :
    ∃ S : Finset (Fin r), S.card = (r + 1) / 2 ∧ ∀ i ∈ S, w ≤ |z i - c| := by
  classical
  obtain ⟨k, rfl⟩ := hr
  set L := (List.ofFn z).insertionSort (· ≤ ·) with hL
  have hperm : L.Perm (List.ofFn z) := List.perm_insertionSort _ _
  have hlen : L.length = 2 * k + 1 := by rw [hperm.length_eq]; simp
  have hpw : L.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  have hmed : NonadaptiveSFT.median z = L[k]'(by omega) := by
    unfold NonadaptiveSFT.median
    rw [hk, ← hL]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < L.length by omega)]
  have cnt : ∀ (p : ℝ → Prop) [DecidablePred p],
      L.countP (fun a => decide (p a)) = (Finset.univ.filter fun i => p (z i)).card := by
    intro p _
    rw [hperm.countP_eq]
    have := Multiset.countP_map z Finset.univ.val (fun a => p a)
    rw [Fin.univ_val_map] at this
    rw [Multiset.coe_countP] at this
    rw [this]
    rfl
  have key1 : ∀ (p : ℝ → Prop) [DecidablePred p],
      (∀ j (hj : k ≤ j) (hj' : j < L.length), p (L[j])) →
      k + 1 ≤ (Finset.univ.filter fun i => p (z i)).card := by
    intro p _ hp
    rw [← cnt p]
    have h1 : (L.drop k).countP (fun a => decide (p a)) = (L.drop k).length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_drop]
      simpa using hp (k + j) (by omega) (by simp at hj; omega)
    have h2 := List.countP_append (p := fun a => decide (p a)) (l₁ := L.take k) (l₂ := L.drop k)
    rw [List.take_append_drop] at h2
    have : (L.drop k).length = k + 1 := by simp; omega
    omega
  have key2 : ∀ (p : ℝ → Prop) [DecidablePred p],
      (∀ j (hj' : j < L.length), j ≤ k → p (L[j])) →
      k + 1 ≤ (Finset.univ.filter fun i => p (z i)).card := by
    intro p _ hp
    rw [← cnt p]
    have h1 : (L.take (k + 1)).countP (fun a => decide (p a)) = (L.take (k + 1)).length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_take]
      simp at hj
      simpa using hp j (by omega) (by omega)
    have h2 := List.countP_append (p := fun a => decide (p a)) (l₁ := L.take (k + 1)) (l₂ := L.drop (k + 1))
    rw [List.take_append_drop] at h2
    have : (L.take (k + 1)).length = k + 1 := by simp; omega
    omega
  have hle : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt
  have hc : ∃ T : Finset (Fin (2 * k + 1)), k + 1 ≤ T.card ∧ ∀ i ∈ T, w ≤ |z i - c| := by
    rw [hmed] at h
    rcases le_abs.mp h with h | h
    · refine ⟨_, key1 (fun a => w ≤ |a - c|) ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
      intro j hj hj'
      have := hle k j (by omega) hj' hj
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨_, key2 (fun a => w ≤ |a - c|) ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
      intro j hj' hj
      have := hle j k hj' (by omega) hj
      refine le_trans ?_ (neg_le_abs _)
      linarith
  obtain ⟨T, hT, hT2⟩ := hc
  obtain ⟨S, hS, hS2⟩ := Finset.exists_subset_card_eq (s := T) (n := k + 1) hT
  refine ⟨S, ?_, fun i hi => hT2 i (hS hi)⟩
  rw [hS2]; omega


section general

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma union_bound {r : ℕ} (m : ℕ) (X : Set Ω) (U : Finset (Fin r) → Set Ω)
    (hX : X ⊆ ⋃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), U S) (c : ℝ)
    (hU : ∀ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), μ.real (U S) ≤ c) :
    μ.real X ≤ (r.choose m : ℝ) * c := by
  calc μ.real X ≤ μ.real (⋃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), U S) :=
        measureReal_mono hX (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), μ.real (U S) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)), c := Finset.sum_le_sum hU
    _ = (r.choose m : ℝ) * c := by simp

lemma choose_le_four {m : ℕ} (hm : 1 ≤ m) : (2 * m - 1).choose m ≤ 4 ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 := Nat.choose_middle_le_pow n
  have h2 : (2 * (n + 1) - 1).choose (n + 1) = (2 * n + 1).choose n := by
    have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [this]
    have := Nat.choose_symm (n := 2 * n + 1) (k := n) (by omega)
    rw [← this]
    congr 1; omega
  simpa [h2] using h1

lemma final_ineq {r : ℕ} (hr : Odd r) (p : ℝ) (hp : 0 ≤ p) :
    (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ≤ 1 / 4 * (4 * p) ^ ((r + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hr
  have h := choose_le_four (m := k + 1) (by omega)
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [e1] at h
  rw [e2]
  have h' : ((2 * k + 1).choose (k + 1) : ℝ) ≤ 4 ^ k := by exact_mod_cast (by simpa using h)
  rw [mul_pow, pow_succ]
  have : (0:ℝ) ≤ p ^ (k + 1) := pow_nonneg hp _
  calc ((2 * k + 1).choose (k + 1) : ℝ) * p ^ (k + 1) ≤ 4 ^ k * p ^ (k + 1) := by gcongr
    _ = 1 / 4 * (4 ^ k * 4 * p ^ (k + 1)) := by ring

/-- independence of events measurable with respect to the sigma-algebras of disjoint groups -/
lemma group_inter {r v : ℕ} (ξ : Fin r × Fin v → Ω → ℂ) (hm : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ μ)
    (A : Fin r → Set Ω)
    (hA : ∀ i, MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance] (A i))
    (S : Finset (Fin r)) : μ (⋂ i ∈ S, A i) = ∏ i ∈ S, μ (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hI := indep_iSup_of_disjoint (μ := μ)
      (m := fun k => MeasurableSpace.comap (ξ k) inferInstance)
      (fun k => (hm k).comap_le) hind.iIndep
      (S := {k : Fin r × Fin v | k.1 = j}) (T := {k : Fin r × Fin v | k.1 ∈ S})
      (by
        rw [Set.disjoint_left]
        intro k hk1 hk2
        exact hj (by simpa [hk1.symm] using hk2))
    have hgrp : ∀ i, MeasurableSet[⨆ k ∈ {k : Fin r × Fin v | k.1 = i},
        MeasurableSpace.comap (ξ k) inferInstance] (A i) := by
      intro i
      have hle : (⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance) ≤
          ⨆ k ∈ {k : Fin r × Fin v | k.1 = i}, MeasurableSpace.comap (ξ k) inferInstance :=
        iSup_le fun b => le_iSup₂_of_le (i, b) rfl le_rfl
      exact hle _ (hA i)
    have hgrpS : MeasurableSet[⨆ k ∈ {k : Fin r × Fin v | k.1 ∈ S},
        MeasurableSpace.comap (ξ k) inferInstance] (⋂ i ∈ S, A i) := by
      refine Finset.measurableSet_biInter S (fun i hi => ?_)
      have hle : (⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance) ≤
          ⨆ k ∈ {k : Fin r × Fin v | k.1 ∈ S}, MeasurableSpace.comap (ξ k) inferInstance :=
        iSup_le fun b => le_iSup₂_of_le (i, b) hi le_rfl
      exact hle _ (hA i)
    rw [Finset.set_biInter_insert, Finset.prod_insert hj, ← ih]
    exact (Indep_iff _ _ _).mp hI _ _ (hgrp j) hgrpS

lemma cheb_sum {v : ℕ} (U : Fin v → Ω → ℝ) (hL : ∀ b, MemLp (U b) 2 μ)
    (h0 : ∀ b, ∫ ω, U b ω ∂μ = 0) (hind : ∀ b c, b ≠ c → IndepFun (U b) (U c) μ)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |∑ b, U b ω|} ≤ (∑ b, ∫ ω, U b ω ^ 2 ∂μ) / c ^ 2 := by
  have hX : MemLp (∑ b, U b) 2 μ := memLp_finsetSum' _ (fun b _ => hL b)
  have hmean : μ[∑ b, U b] = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun b _ => (hL b).integrable (by norm_num))]
    simp [h0]
  have hvar : variance (∑ b, U b) μ = ∑ b, ∫ ω, U b ω ^ 2 ∂μ := by
    rw [IndepFun.variance_sum (fun b _ => hL b) (fun b _ c _ hbc => hind b c hbc)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [variance_of_integral_eq_zero (hL b).aemeasurable (h0 b)]
  have := meas_ge_le_variance_div_sq hX hc
  rw [hmean, hvar] at this
  have hset : {ω | c ≤ |(∑ b, U b) ω - 0|} = {ω | c ≤ |∑ b, U b ω|} := by
    ext ω; simp
  rw [hset] at this
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
  rw [ENNReal.toReal_ofReal] at h2
  · exact h2
  · apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun b _ => integral_nonneg fun ω => sq_nonneg _

omit [IsProbabilityMeasure μ] in
lemma grp_meas {r v : ℕ} (ξ : Fin r × Fin v → Ω → ℂ) (i : Fin r) (T : Set (Fin v → ℂ))
    (hT : MeasurableSet T) :
    MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance]
      {ω | (fun b => ξ (i, b) ω) ∈ T} := by
  have hg : Measurable[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance]
      (fun ω b => ξ (i, b) ω) := by
    refine @measurable_pi_lambda Ω (Fin v) (fun _ => ℂ)
      (⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance) _ _ (fun b => ?_)
    exact (comap_measurable (ξ (i, b))).mono
      (le_iSup (fun b => MeasurableSpace.comap (ξ (i, b)) inferInstance) b) le_rfl
  exact hg hT

lemma prod_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ) (p : ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ p) : ∏ i ∈ S, f i ≤ p ^ S.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => h1 i)

open Classical in
lemma part1 {r : ℕ} (hr : Odd r) (p : ℝ) (hp0 : 0 ≤ p) (E : Fin r → Set Ω)
    (hind : iIndepSet E μ) (hE : ∀ i, (μ (E i)).toReal ≤ p) :
    (μ {ω | (r + 1) / 2 ≤ (Finset.univ.filter fun i => ω ∈ E i).card}).toReal ≤
      (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) := by
  classical
  have := union_bound (μ := μ) ((r + 1) / 2)
    {ω | (r + 1) / 2 ≤ (Finset.univ.filter fun i => ω ∈ E i).card}
    (fun S => ⋂ i ∈ S, E i) ?_ (p ^ ((r + 1) / 2)) ?_
  · exact this
  · intro ω hω
    obtain ⟨T, hT, hT2⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun i => ω ∈ E i)
      (n := (r + 1) / 2) hω
    simp only [Set.mem_iUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT2⟩, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact (Finset.mem_filter.mp (hT hi)).2
  · intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    rw [measureReal_def, hind.meas_biInter S, ENNReal.toReal_prod, ← hc]
    exact prod_bound S _ p (fun i => ENNReal.toReal_nonneg) hE

end general

section two

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma re_mean {v : ℕ} (hv : 1 ≤ v) (x : ℂ) (y : Fin v → ℂ) :
    ((1 / (v : ℂ)) * ∑ b, y b - x).re = (1 / (v : ℝ)) * ∑ b, (y b - x).re ∧
    ((1 / (v : ℂ)) * ∑ b, y b - x).im = (1 / (v : ℝ)) * ∑ b, (y b - x).im := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  have h : (1 / (v : ℂ)) * ∑ b, y b - x = ((1 / (v : ℝ) : ℝ) : ℂ) * ∑ b, (y b - x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
    simp
  rw [h]
  constructor
  · rw [Complex.re_ofReal_mul, Complex.re_sum]
  · rw [Complex.im_ofReal_mul, Complex.im_sum]

lemma part2 {r : ℕ} (hr : Odd r) (x : ℂ) (ν w : ℝ) (hν : 0 ≤ ν) (hw : 0 < w) (v : ℕ)
    (hv : 1 ≤ v) (ξ : Fin r × Fin v → Ω → ℂ) (hm : ∀ ib, Measurable (ξ ib))
    (hind : iIndepFun ξ μ) (hint : ∀ ib, Integrable (ξ ib) μ)
    (hmean : ∀ ib, ∫ ω, ξ ib ω ∂μ = x)
    (hint2 : ∀ ib, Integrable (fun ω => ‖ξ ib ω - x‖ ^ 2) μ)
    (hvar : ∀ ib, ∫ ω, ‖ξ ib ω - x‖ ^ 2 ∂μ ≤ ν) :
    (μ {ω | Real.sqrt 2 * w ≤
      ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖}).toReal ≤
      (r.choose ((r + 1) / 2) : ℝ) * (min 1 (ν / (v * w ^ 2))) ^ ((r + 1) / 2) := by
  classical
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  set P : ℝ := ν / (v * w ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  set m := (r + 1) / 2 with hmdef
  have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hr; omega
  -- real and imaginary parts
  let U : Fin r × Fin v → Ω → ℝ := fun ib ω => (ξ ib ω - x).re
  let W : Fin r × Fin v → Ω → ℝ := fun ib ω => (ξ ib ω - x).im
  have hUm : ∀ ib, Measurable (U ib) := fun ib => by
    exact Complex.continuous_re.measurable.comp ((hm ib).sub_const x)
  have hWm : ∀ ib, Measurable (W ib) := fun ib => by
    exact Complex.continuous_im.measurable.comp ((hm ib).sub_const x)
  have hsq : ∀ ib ω, U ib ω ^ 2 + W ib ω ^ 2 = ‖ξ ib ω - x‖ ^ 2 := by
    intro ib ω
    simp only [U, W]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hUi : ∀ ib, Integrable (fun ω => U ib ω ^ 2) μ := fun ib =>
    (hint2 ib).mono' ((hUm ib).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have := hsq ib ω
        have h2 : 0 ≤ W ib ω ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith)
  have hWi : ∀ ib, Integrable (fun ω => W ib ω ^ 2) μ := fun ib =>
    (hint2 ib).mono' ((hWm ib).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have := hsq ib ω
        have h2 : 0 ≤ U ib ω ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith)
  have hUL : ∀ ib, MemLp (U ib) 2 μ := fun ib =>
    (memLp_two_iff_integrable_sq (hUm ib).aestronglyMeasurable).mpr (hUi ib)
  have hWL : ∀ ib, MemLp (W ib) 2 μ := fun ib =>
    (memLp_two_iff_integrable_sq (hWm ib).aestronglyMeasurable).mpr (hWi ib)
  have hdiff : ∀ ib, ∫ ω, (ξ ib ω - x) ∂μ = 0 := fun ib => by
    rw [integral_sub (hint ib) (integrable_const x), hmean ib]; simp
  have hU0 : ∀ ib, ∫ ω, U ib ω ∂μ = 0 := fun ib => by
    have hi : Integrable (fun ω => ξ ib ω - x) μ := (hint ib).sub (integrable_const x)
    have := integral_re hi
    rw [hdiff ib] at this
    simpa [U] using this
  have hW0 : ∀ ib, ∫ ω, W ib ω ∂μ = 0 := fun ib => by
    have hi : Integrable (fun ω => ξ ib ω - x) μ := (hint ib).sub (integrable_const x)
    have := integral_im hi
    rw [hdiff ib] at this
    simpa [W] using this
  have hUW : ∀ ib, ∫ ω, U ib ω ^ 2 ∂μ + ∫ ω, W ib ω ^ 2 ∂μ ≤ ν := fun ib => by
    rw [← integral_add (hUi ib) (hWi ib)]
    have : (fun ω => U ib ω ^ 2 + W ib ω ^ 2) = fun ω => ‖ξ ib ω - x‖ ^ 2 := funext (hsq ib)
    rw [this]; exact hvar ib
  have hU_ind : ∀ i b c, b ≠ c → IndepFun (U (i, b)) (U (i, c)) μ := by
    intro i b c hbc
    have h1 := hind.indepFun (i := (i, b)) (j := (i, c)) (by simpa using hbc)
    exact h1.comp (Complex.continuous_re.measurable.comp (measurable_id.sub_const x))
      (Complex.continuous_re.measurable.comp (measurable_id.sub_const x))
  have hW_ind : ∀ i b c, b ≠ c → IndepFun (W (i, b)) (W (i, c)) μ := by
    intro i b c hbc
    have h1 := hind.indepFun (i := (i, b)) (j := (i, c)) (by simpa using hbc)
    exact h1.comp (Complex.continuous_im.measurable.comp (measurable_id.sub_const x))
      (Complex.continuous_im.measurable.comp (measurable_id.sub_const x))
  -- the events
  let A : Fin r → Set Ω := fun i => {ω | (v : ℝ) * w ≤ |∑ b, U (i, b) ω|}
  let B : Fin r → Set Ω := fun i => {ω | (v : ℝ) * w ≤ |∑ b, W (i, b) ω|}
  let s : Fin r → ℝ := fun i => (∑ b, ∫ ω, U (i, b) ω ^ 2 ∂μ) / ((v : ℝ) * w) ^ 2
  let t : Fin r → ℝ := fun i => (∑ b, ∫ ω, W (i, b) ω ^ 2 ∂μ) / ((v : ℝ) * w) ^ 2
  have hvw : 0 < (v : ℝ) * w := by positivity
  have hAs : ∀ i, μ.real (A i) ≤ s i := fun i =>
    cheb_sum (fun b => U (i, b)) (fun b => hUL _) (fun b => hU0 _) (hU_ind i) hvw
  have hBt : ∀ i, μ.real (B i) ≤ t i := fun i =>
    cheb_sum (fun b => W (i, b)) (fun b => hWL _) (fun b => hW0 _) (hW_ind i) hvw
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun b _ => integral_nonneg fun ω => sq_nonneg _
  have ht0 : ∀ i, 0 ≤ t i := fun i => by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun b _ => integral_nonneg fun ω => sq_nonneg _
  have hst : ∀ i, s i + t i ≤ P := fun i => by
    have h1 : s i + t i = (∑ b, (∫ ω, U (i, b) ω ^ 2 ∂μ + ∫ ω, W (i, b) ω ^ 2 ∂μ)) /
        ((v : ℝ) * w) ^ 2 := by
      simp only [s, t, Finset.sum_add_distrib]; ring
    rw [h1]
    have h2 : ∑ b, (∫ ω, U (i, b) ω ^ 2 ∂μ + ∫ ω, W (i, b) ω ^ 2 ∂μ) ≤ v * ν := by
      calc _ ≤ ∑ _b : Fin v, ν := Finset.sum_le_sum fun b _ => hUW _
        _ = v * ν := by simp
    rw [hP, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (v * ν) * (v * w ^ 2) := by gcongr
      _ = ν * ((v : ℝ) * w) ^ 2 := by ring
  -- independence of the events across groups
  have hAm : ∀ i, MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance] (A i) := by
    intro i
    have hT : MeasurableSet {y : Fin v → ℂ | (v : ℝ) * w ≤ |∑ b, (y b - x).re|} := by
      refine measurableSet_le measurable_const ?_
      fun_prop
    exact grp_meas ξ i _ hT
  have hBm : ∀ i, MeasurableSet[⨆ b, MeasurableSpace.comap (ξ (i, b)) inferInstance] (B i) := by
    intro i
    have hT : MeasurableSet {y : Fin v → ℂ | (v : ℝ) * w ≤ |∑ b, (y b - x).im|} := by
      refine measurableSet_le measurable_const ?_
      fun_prop
    exact grp_meas ξ i _ hT
  -- the inclusion
  have hsub : {ω | Real.sqrt 2 * w ≤
      ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖} ⊆
      ⋃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin r)),
        ((⋂ i ∈ S, A i) ∪ (⋂ i ∈ S, B i)) := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    set lam := NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) with hlam
    have hnorm : ‖lam - x‖ ^ 2 = (lam - x).re ^ 2 + (lam - x).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hbig : w ≤ |(lam - x).re| ∨ w ≤ |(lam - x).im| := by
      by_contra hcon
      push_neg at hcon
      have h1 : (lam - x).re ^ 2 < w ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hcon.1 (abs_nonneg _) (by norm_num)
      have h2 : (lam - x).im ^ 2 < w ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hcon.2 (abs_nonneg _) (by norm_num)
      have h3 : (Real.sqrt 2 * w) ^ 2 ≤ ‖lam - x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hω 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm] at h3
      linarith
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_iInter]
    rcases hbig with h | h
    · obtain ⟨S, hS, hS2⟩ := median_dev hr (fun i => ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).re) x.re w
        (by simpa [hlam, NonadaptiveSFT.cmedian] using h)
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Or.inl ?_⟩
      intro i hi
      have h1 := hS2 i hi
      have h2 := (re_mean hv x (fun b => ξ (i, b) ω)).1
      show (v : ℝ) * w ≤ |∑ b, (ξ (i, b) ω - x).re|
      have h3 : ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).re - x.re =
          (1 / (v : ℝ)) * ∑ b, (ξ (i, b) ω - x).re := by
        rw [← h2]; simp
      rw [h3, abs_mul, abs_of_pos (by positivity)] at h1
      have : (v : ℝ) * w ≤ (v : ℝ) * ((1 / (v : ℝ)) * |∑ b, (ξ (i, b) ω - x).re|) := by
        gcongr
      rwa [← mul_assoc, mul_one_div_cancel hvpos.ne', one_mul] at this
    · obtain ⟨S, hS, hS2⟩ := median_dev hr (fun i => ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).im) x.im w
        (by simpa [hlam, NonadaptiveSFT.cmedian] using h)
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Or.inr ?_⟩
      intro i hi
      have h1 := hS2 i hi
      have h2 := (re_mean hv x (fun b => ξ (i, b) ω)).2
      show (v : ℝ) * w ≤ |∑ b, (ξ (i, b) ω - x).im|
      have h3 : ((1 / (v : ℂ)) * ∑ b, ξ (i, b) ω).im - x.im =
          (1 / (v : ℝ)) * ∑ b, (ξ (i, b) ω - x).im := by
        rw [← h2]; simp
      rw [h3, abs_mul, abs_of_pos (by positivity)] at h1
      have : (v : ℝ) * w ≤ (v : ℝ) * ((1 / (v : ℝ)) * |∑ b, (ξ (i, b) ω - x).im|) := by
        gcongr
      rwa [← mul_assoc, mul_one_div_cancel hvpos.ne', one_mul] at this
  -- the union bound
  have hmain : (μ {ω | Real.sqrt 2 * w ≤
      ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖}).toReal ≤
      (r.choose m : ℝ) * P ^ m := by
    refine union_bound (μ := μ) m _ (fun S => (⋂ i ∈ S, A i) ∪ (⋂ i ∈ S, B i)) hsub _ ?_
    intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def, measureReal_def, group_inter ξ hm hind A hAm S,
      group_inter ξ hm hind B hBm S, ENNReal.toReal_prod, ENNReal.toReal_prod]
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨i0, hi0⟩ := hne
    have := Finset.prod_add_prod_le (s := S) (i := i0)
      (f := fun _ => P) (g := fun i => (μ (A i)).toReal) (h := fun i => (μ (B i)).toReal) hi0
      (by
        have h1 := hAs i0
        have h2 := hBt i0
        have := hst i0
        simp only [measureReal_def] at h1 h2
        linarith)
      (fun j _ _ => by
        have h1 := hAs j
        have := hst j
        have := ht0 j
        simp only [measureReal_def] at h1
        linarith)
      (fun j _ _ => by
        have h1 := hBt j
        have := hst j
        have := hs0 j
        simp only [measureReal_def] at h1
        linarith)
      (fun j _ => ENNReal.toReal_nonneg) (fun j _ => ENNReal.toReal_nonneg)
    simpa [hc] using this
  rcases le_total P 1 with hP1 | hP1
  · rw [min_eq_right hP1]; exact hmain
  · rw [min_eq_left hP1, one_pow, mul_one]
    have h1 : (μ {ω | Real.sqrt 2 * w ≤
        ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖}).toReal ≤ 1 := by
      have := measureReal_le_one (μ := μ) (s := {ω | Real.sqrt 2 * w ≤
        ‖NonadaptiveSFT.cmedian (fun i => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω) - x‖})
      simpa [measureReal_def] using this
    have h2 : (1 : ℝ) ≤ (r.choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by obtain ⟨k, rfl⟩ := hr; omega)
    linarith

end two



end NonadaptiveSFT.Dev.Lemma5


namespace NonadaptiveSFT

open Classical in
theorem chk_lemma_5 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ) (hr : Odd r) :
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (E : Fin r → Set Ω), (∀ i, MeasurableSet (E i)) →
      iIndepSet E μ → (∀ i, (μ (E i)).toReal ≤ p) →
      let count : Ω → ℕ := fun ω => (Finset.univ.filter fun i => ω ∈ E i).card
      (μ {ω | (r + 1) / 2 ≤ count ω}).toReal ≤ (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ∧
      (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ≤ 1 / 4 * (4 * p) ^ ((r + 1) / 2)) ∧
    (∀ (x : ℂ) (ν w : ℝ), 0 ≤ ν → 0 < w → ∀ (v : ℕ), 1 ≤ v →
      ∀ ξ : Fin r × Fin v → Ω → ℂ, (∀ ib, Measurable (ξ ib)) → iIndepFun ξ μ →
      (∀ ib, Integrable (ξ ib) μ) → (∀ ib, ∫ ω, ξ ib ω ∂μ = x) →
      (∀ ib, Integrable (fun ω => ‖ξ ib ω - x‖ ^ 2) μ) →
      (∀ ib, ∫ ω, ‖ξ ib ω - x‖ ^ 2 ∂μ ≤ ν) →
      let mean : Fin r → Ω → ℂ := fun i ω => (1 / (v : ℂ)) * ∑ b, ξ (i, b) ω
      let lam : Ω → ℂ := fun ω => cmedian fun i => mean i ω
      let p : ℝ := min 1 (ν / (v * w ^ 2))
      (μ {ω | Real.sqrt 2 * w ≤ ‖lam ω - x‖}).toReal ≤
          (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ∧
        (r.choose ((r + 1) / 2) : ℝ) * p ^ ((r + 1) / 2) ≤ 1 / 4 * (4 * p) ^ ((r + 1) / 2)) := by
  refine ⟨?_, ?_⟩
  · intro p hp0 hp1 E hE hind hpE count
    exact ⟨Dev.Lemma5.part1 hr p hp0 E hind hpE, Dev.Lemma5.final_ineq hr p hp0⟩
  · intro x ν w hν hw v hv ξ hm hind hint hmean hint2 hvar mean lam p
    have hp0 : 0 ≤ p := by
      have : 0 ≤ ν / (v * w ^ 2) := by positivity
      exact le_min zero_le_one this
    exact ⟨Dev.Lemma5.part2 hr x ν w hν hw v hv ξ hm hind hint hmean hint2 hvar,
      Dev.Lemma5.final_ineq hr p hp0⟩

end NonadaptiveSFT
end

section
open scoped BigOperators

namespace NonadaptiveSFT.Dev.Lemma16

open NonadaptiveSFT

/-! ### Part 1: the lexicographic key is injective -/

def dig (B d : ℕ) (v : Fin d → ℕ) : ℕ := ∑ i : Fin d, v i * B ^ (d - 1 - (i : ℕ))

lemma dig_succ (B d : ℕ) (v : Fin (d + 1) → ℕ) :
    dig B (d + 1) v = v 0 * B ^ d + dig B d (fun i => v i.succ) := by
  unfold dig
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have : d + 1 - 1 - ((x : ℕ) + 1) = d - 1 - (x : ℕ) := by omega
  rw [this]

lemma dig_lt (B : ℕ) (hB : 1 ≤ B) (d : ℕ) (v : Fin d → ℕ) (hv : ∀ i, v i < B) :
    dig B d v < B ^ d := by
  induction d with
  | zero => simp [dig]
  | succ d ih =>
    rw [dig_succ]
    have h1 := ih (fun i => v i.succ) (fun i => hv _)
    have h2 : v 0 + 1 ≤ B := hv 0
    have h3 : (v 0 + 1) * B ^ d ≤ B * B ^ d := Nat.mul_le_mul_right _ h2
    rw [pow_succ]
    nlinarith

lemma dig_inj (B : ℕ) (hB : 1 ≤ B) (d : ℕ) (v w : Fin d → ℕ) (hv : ∀ i, v i < B)
    (hw : ∀ i, w i < B) (h : dig B d v = dig B d w) : v = w := by
  induction d with
  | zero => funext i; exact i.elim0
  | succ d ih =>
    rw [dig_succ, dig_succ] at h
    have hr1 := dig_lt B hB d (fun i => v i.succ) (fun i => hv _)
    have hr2 := dig_lt B hB d (fun i => w i.succ) (fun i => hw _)
    have hpos : 0 < B ^ d := by positivity
    have hd : v 0 = w 0 := by
      have e1 : (v 0 * B ^ d + dig B d (fun i => v i.succ)) / B ^ d = v 0 := by
        rw [mul_comm (v 0), Nat.mul_add_div hpos, Nat.div_eq_of_lt hr1]; simp
      have e2 : (w 0 * B ^ d + dig B d (fun i => w i.succ)) / B ^ d = w 0 := by
        rw [mul_comm (w 0), Nat.mul_add_div hpos, Nat.div_eq_of_lt hr2]; simp
      rw [← e1, ← e2, h]
    rw [hd] at h
    have h' := Nat.add_left_cancel h
    have := ih (fun i => v i.succ) (fun i => w i.succ) (fun i => hv _) (fun i => hw _) h'
    funext i
    refine Fin.cases hd (fun j => ?_) i
    exact congrFun this j

lemma lexKey_inj (a d : ℕ) : Function.Injective (lexKey a d) := by
  intro f g hfg
  have hB : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have h : dig (2 ^ a) d (fun i => (f i).val) = dig (2 ^ a) d (fun i => (g i).val) := hfg
  have := dig_inj (2 ^ a) hB d _ _ (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _) h
  funext i
  exact ZMod.val_injective _ (congrFun this i)

/-! ### Part 2: |Ω| < 17 s (copied selection-count lemmas) -/

section sel
variable {ι : Type*} [Fintype ι]

open Classical in
/-- Beaters of `f`. -/
noncomputable def beat (key : ι → ℕ) (Y : ι → ℂ) (f : ι) : Finset ι :=
  Finset.univ.filter fun g => ‖Y f‖ < ‖Y g‖ ∨ (‖Y g‖ = ‖Y f‖ ∧ key g < key f)

lemma mem_selected (key : ι → ℕ) (k : ℕ) (Y : ι → ℂ) (f : ι) :
    f ∈ selected key k Y ↔ (beat key Y f).card < k := by
  classical
  unfold selected beat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma beat_total (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) (f g : ι)
    (hfg : f ≠ g) : g ∈ beat key Y f ∨ f ∈ beat key Y g := by
  classical
  unfold beat
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hk : key f ≠ key g := fun h => hfg (hkey h)
  rcases lt_trichotomy ‖Y f‖ ‖Y g‖ with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hk with h2 | h2
    · exact Or.inr (Or.inr ⟨h, h2⟩)
    · exact Or.inl (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

lemma beat_trans (key : ι → ℕ) (Y : ι → ℂ) (f g : ι) (h : g ∈ beat key Y f) :
    beat key Y g ⊆ beat key Y f := by
  classical
  intro x hx
  unfold beat at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  rcases h with h | ⟨h1, h2⟩ <;> rcases hx with hx | ⟨hx1, hx2⟩
  · exact Or.inl (lt_trans h hx)
  · exact Or.inl (hx1 ▸ h)
  · exact Or.inl (h1 ▸ hx)
  · exact Or.inr ⟨hx1.trans h1, lt_trans hx2 h2⟩

lemma beat_self (key : ι → ℕ) (Y : ι → ℂ) (f : ι) : f ∉ beat key Y f := by
  classical
  unfold beat
  simp

lemma beat_inj (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) :
    Function.Injective fun f => (beat key Y f).card := by
  intro f g hfg
  by_contra hne
  simp only at hfg
  rcases beat_total key hkey Y f g hne with h | h
  · have hs : beat key Y g ⊂ beat key Y f :=
      Finset.ssubset_iff_subset_ne.2 ⟨beat_trans key Y f g h, fun e => by
        rw [← e] at h; exact beat_self key Y g h⟩
    have := Finset.card_lt_card hs
    omega
  · have hs : beat key Y f ⊂ beat key Y g :=
      Finset.ssubset_iff_subset_ne.2 ⟨beat_trans key Y g f h, fun e => by
        rw [← e] at h; exact beat_self key Y f h⟩
    have := Finset.card_lt_card hs
    omega

lemma card_selected (key : ι → ℕ) (hkey : Function.Injective key) (Y : ι → ℂ) (k : ℕ)
    (hk : k ≤ Fintype.card ι) : (selected key k Y).card = k := by
  classical
  set r : ι → ℕ := fun f => (beat key Y f).card with hr
  have hinj : Function.Injective r := beat_inj key hkey Y
  have hlt : ∀ f, r f < Fintype.card ι := by
    intro f
    have : beat key Y f ⊆ Finset.univ.erase f := fun g hg => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact beat_self key Y _ hg
    have h2 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h2
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨f⟩
    simp only [hr]; omega
  have himg : Finset.univ.image r = Finset.range (Fintype.card ι) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨f, rfl⟩ := hx
      exact Finset.mem_range.2 (hlt f)
    · rw [Finset.card_image_of_injective _ hinj]; simp
  have : (selected key k Y).image r = Finset.range k := by
    ext x
    simp only [Finset.mem_image, mem_selected, Finset.mem_range]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hx
      have : x ∈ Finset.univ.image r := by rw [himg]; exact Finset.mem_range.2 (by omega)
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
      obtain ⟨f, rfl⟩ := this
      exact ⟨f, hx, rfl⟩
  have h2 := congrArg Finset.card this
  rw [Finset.card_image_of_injective _ hinj] at h2
  simpa using h2

lemma l2_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : l2 v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]

end sel

lemma card_Omega (a d : ℕ) (s : ℕ) (hs : 2 ≤ s) (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 ≤ τ)
    (X : G a d → ℂ) (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2) :
    ((Omega X τ).card : ℝ) < 17 * s := by
  classical
  set sel := selected (lexKey a d) s (hat X) with hsel
  have hcardG : Fintype.card (G a d) = 2 ^ (a * d) := by
    simp [G, ZMod.card, pow_mul, Fintype.card_fun]
  have hcs : sel.card = s :=
    card_selected (lexKey a d) (lexKey_inj a d) (hat X) s (by rw [hcardG]; exact hsN.le)
  set B := Omega X τ \ sel with hB
  have hsig : sigma (lexKey a d) s (hat X) ^ 2 = ∑ f, ‖(hat X - Hk (lexKey a d) s (hat X)) f‖ ^ 2 :=
    l2_sq _
  have hBsum : ∑ f ∈ B, ‖hat X f‖ ^ 2 ≤ sigma (lexKey a d) s (hat X) ^ 2 := by
    rw [hsig]
    calc ∑ f ∈ B, ‖hat X f‖ ^ 2
        = ∑ f ∈ B, ‖(hat X - Hk (lexKey a d) s (hat X)) f‖ ^ 2 := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hf' : f ∉ sel := (Finset.mem_sdiff.1 hf).2
          simp [Hk, ← hsel, hf']
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  have hBlt : (B.card : ℝ) < 16 * s := by
    rcases B.eq_empty_or_nonempty with he | hne
    · rw [he]; simp; positivity
    · have hlt : ∑ f ∈ B, (τ / 4) ^ 2 < ∑ f ∈ B, ‖hat X f‖ ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty hne fun f hf => ?_
        have h1 : τ / 4 < ‖hat X f‖ := by
          have := (Finset.mem_sdiff.1 hf).1
          simpa [Omega] using this
        have h0 : 0 ≤ τ / 4 := by positivity
        nlinarith
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hτ2 : 0 < τ := by
        by_contra hh
        have : τ = 0 := le_antisymm (not_lt.1 hh) hτ
        subst this
        simp at hlt
        have : (0:ℝ) ≤ ∑ f ∈ B, ‖hat X f‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [hBsum, h33]
      have : (B.card : ℝ) * (τ / 4) ^ 2 < s * τ ^ 2 := lt_of_lt_of_le hlt (hBsum.trans h33)
      have h3 : 0 < τ ^ 2 := by positivity
      nlinarith
  have hsub : Omega X τ ⊆ B ∪ sel := by
    intro f hf
    by_cases h : f ∈ sel
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hf, h⟩)
  have h1 : (Omega X τ).card ≤ B.card + s := by
    calc (Omega X τ).card ≤ (B ∪ sel).card := Finset.card_le_card hsub
      _ ≤ B.card + sel.card := Finset.card_union_le _ _
      _ = _ := by rw [hcs]
  have h2 : ((Omega X τ).card : ℝ) ≤ B.card + s := by exact_mod_cast h1
  linarith

/-! ### Part 3: the abstract analytic estimate (40)-(42) -/

/-! ### Part 4: loop invariants -/

section loop

variable {a d N : ℕ} (X : G a d → ℂ) (U : Fin N → G a d) (s : ℕ) (τ : ℝ)
  (loc : ℕ → Option (Finset (G a d)))

lemma bls_sq : bls ^ 2 = 255 / 4 := by
  unfold bls
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma l2_restrict_sq (v : G a d → ℂ) (A : Finset (G a d)) :
    l2 (restrict v (↑A)) ^ 2 = ∑ f ∈ A, ‖v f‖ ^ 2 := by
  classical
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => f ∈ A)]
  have h1 : ∑ f ∈ Finset.univ.filter (fun f => f ∈ A), ‖restrict v (↑A) f‖ ^ 2 =
      ∑ f ∈ A, ‖v f‖ ^ 2 := by
    have : Finset.univ.filter (fun f => f ∈ A) = A := by ext; simp
    rw [this]
    refine Finset.sum_congr rfl fun f hf => ?_
    simp [restrict, hf]
  have h2 : ∑ f ∈ Finset.univ.filter (fun f => ¬ f ∈ A), ‖restrict v (↑A) f‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun f hf => ?_
    have : f ∉ A := (Finset.mem_filter.1 hf).2
    simp [restrict, this]
  rw [h1, h2, add_zero]

end loop

end NonadaptiveSFT.Dev.Lemma16

namespace NonadaptiveSFT

open NonadaptiveSFT.Dev.Lemma16

end NonadaptiveSFT
end

section
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace NonadaptiveSFT.Dev.Lemma20

open NonadaptiveSFT NonadaptiveSFT.Dev.Prop8

variable {a d s : ℕ}

lemma pair_comm (f t : G a d) : pair f t = pair t f := by
  simp [pair, mul_comm]

lemma chi_comm (f t : G a d) : chi f t = chi t f := by
  simp [chi, pair_comm f t]

lemma pair_neg_left (f t : G a d) : pair (-f) t = - pair f t := by
  simp [pair, Finset.sum_neg_distrib]

lemma chi_neg_left (f t : G a d) : chi (-f) t = (starRingEnd ℂ) (chi f t) := by
  rw [chi_eq_psi, chi_eq_psi, pair_neg_left, psi_neg_conj]

lemma norm_chi (f t : G a d) : ‖chi f t‖ = 1 := by
  have h : chi f t * (starRingEnd ℂ) (chi f t) = 1 := by
    rw [← chi_neg_left, ← chi_add_left]; simp [chi_zero_left]
  have h2 : ‖chi f t‖ ^ 2 = 1 := by
    rw [Complex.mul_conj] at h
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h
  nlinarith [norm_nonneg (chi f t)]

/-- orthogonality in the second variable -/
lemma orth_sum (g f : G a d) :
    ∑ t : G a d, chi g t * (starRingEnd ℂ) (chi f t) = if g = f then (2 : ℂ) ^ (a * d) else 0 := by
  have : ∀ t, chi g t * (starRingEnd ℂ) (chi f t) = chi (g - f) t := by
    intro t
    rw [sub_eq_add_neg, chi_add_left, chi_neg_left]
  simp only [this]
  rw [sum_chi_univ]
  by_cases h : g = f <;> simp [h, sub_eq_zero]

lemma hat_residual (X : G a d → ℂ) {n : ℕ} (U : Fin n → G a d) (S : Finset (G a d)) :
    hat (residual X U S) = hat X - fit X U S := by
  classical
  funext f
  have hN : (2 : ℂ) ^ (a * d) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [hat, residual, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have h2 : ∑ t : G a d, (∑ g ∈ S, fit X U S g * chi g t) * (starRingEnd ℂ) (chi f t)
      = ∑ g ∈ S, fit X U S g * (if g = f then (2 : ℂ) ^ (a * d) else 0) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← orth_sum g f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [h2]
  congr 1
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  unfold fit
  by_cases hf : f ∈ S <;> simp [hf] <;> field_simp

lemma inversion (R : G a d → ℂ) (t : G a d) : ∑ f, hat R f * chi f t = R t := by
  have hN : (2 : ℂ) ^ (a * d) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [hat]
  have : ∀ f : G a d, (1 / (2 : ℂ) ^ (a * d) * ∑ u, R u * (starRingEnd ℂ) (chi f u)) * chi f t
      = 1 / (2 : ℂ) ^ (a * d) * ∑ u, R u * chi f (t - u) := by
    intro f
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sub_eq_add_neg, chi_add_right, ← chi_conj]; ring
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ u : G a d, ∑ f : G a d, R u * chi f (t - u) = if u = t then R u * (2 : ℂ) ^ (a * d) else 0 := by
    intro u
    rw [← Finset.mul_sum]
    simp_rw [chi_comm _ (t - u)]
    rw [sum_chi_univ]
    by_cases h : u = t
    · simp [h]
    · have : t - u ≠ 0 := fun h' => h (sub_eq_zero.mp h').symm
      simp [h, this]
  simp_rw [h2]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  field_simp

lemma parseval (R : G a d → ℂ) :
    ∑ t, ‖R t‖ ^ 2 = (2 : ℝ) ^ (a * d) * ∑ f, ‖hat R f‖ ^ 2 := by
  have hN : (2 : ℂ) ^ (a * d) ≠ 0 := pow_ne_zero _ two_ne_zero
  apply Complex.ofReal_injective
  push_cast
  have e1 : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [e1]
  -- Σ_t R t conj R t = Σ_t (Σ_f R̂ f χ_f t) conj R t
  have h1 : ∑ t, R t * (starRingEnd ℂ) (R t) = ∑ t, (∑ f, hat R f * chi f t) * (starRingEnd ℂ) (R t) := by
    simp_rw [inversion]
  rw [h1]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : (starRingEnd ℂ) (hat R f) = (1 / (2 : ℂ) ^ (a * d)) * ∑ t, (starRingEnd ℂ) (R t) * chi f t := by
    simp [hat, map_sum, map_mul, map_div₀, map_pow, map_ofNat]
  rw [this]
  have h3 : ∑ t, hat R f * chi f t * (starRingEnd ℂ) (R t) = hat R f * ∑ t, (starRingEnd ℂ) (R t) * chi f t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [h3]
  field_simp


/-! ### The uniform probability space -/

noncomputable def unif (a d : ℕ) : Measure (G a d) := (PMF.uniformOfFintype (G a d)).toMeasure

instance : IsProbabilityMeasure (unif a d) := by
  unfold unif; infer_instance

noncomputable def mu (a d n : ℕ) : Measure (Fin n → G a d) := Measure.pi fun _ => unif a d

instance (n : ℕ) : IsProbabilityMeasure (mu a d n) := by
  unfold mu; infer_instance

lemma unif_singleton (t : G a d) : (unif a d).real {t} = 1 / (2 : ℝ) ^ (a * d) := by
  unfold unif Measure.real
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply, G, ZMod.card, Fintype.card_fun, pow_mul]

lemma integral_unif (g : G a d → ℂ) : ∫ t, g t ∂(unif a d) = (1 / (2 : ℂ) ^ (a * d)) * ∑ t, g t := by
  rw [integral_fintype Integrable.of_finite]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [unif_singleton]
  simp [Complex.real_smul]

lemma integral_unif_real (g : G a d → ℝ) : ∫ t, g t ∂(unif a d) = (1 / (2 : ℝ) ^ (a * d)) * ∑ t, g t := by
  rw [integral_fintype Integrable.of_finite]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [unif_singleton]
  simp

open Classical in
lemma mu_real {n : ℕ} (E : (Fin n → G a d) → Prop) :
    (mu a d n {ω | E ω}).toReal =
      ((Finset.univ.filter E).card : ℝ) / (Fintype.card (G a d) : ℝ) ^ n := by
  classical
  have h1 : {ω | E ω} = ↑(Finset.univ.filter E) := by ext; simp
  rw [h1, ← sum_measure_singleton]
  unfold mu
  simp_rw [Measure.pi_singleton]
  have h2 : ∀ x : Fin n → G a d, ∏ i, (unif a d) {x i} = ((Fintype.card (G a d) : ENNReal))⁻¹ ^ n := by
    intro x
    simp only [unif, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h2]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul]
  simp [ENNReal.toReal_inv, ENNReal.toReal_pow, div_eq_mul_inv]

lemma sampleProb_eq {n : ℕ} (E : (Fin n → G a d) → Prop) :
    sampleProb n E = (mu a d n {ω | E ω}).toReal := by
  classical
  rw [mu_real]; unfold sampleProb; congr

lemma integral_coord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h : G a d → E) (j : Fin n) :
    ∫ ω, h (ω j) ∂(mu a d n) = ∫ t, h t ∂(unif a d) := by
  have hm := measurePreserving_eval (fun _ : Fin n => unif a d) j
  have : ∫ t, h t ∂(unif a d) = ∫ t, h t ∂(Measure.map (Function.eval j) (mu a d n)) := by
    unfold mu; rw [hm.map_eq]
  rw [this, integral_map (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aestronglyMeasurable]


/-! ### The residual energy bound (45) -/

open NonadaptiveSFT.Dev.Lemma16 in
lemma tail_energy (hs : 2 ≤ s) (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 < τ) (X : G a d → ℂ)
    (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2) (S : Finset (G a d))
    (hheavy : ∀ f, τ / 2 ≤ ‖hat X f‖ → f ∈ S) :
    ∑ f ∈ Omega X τ \ S, ‖hat X f‖ ^ 2 ≤ 5 / 4 * (s * τ ^ 2) := by
  classical
  set sel := selected (lexKey a d) s (hat X) with hsel
  have hcardG : Fintype.card (G a d) = 2 ^ (a * d) := by
    simp [G, ZMod.card, pow_mul, Fintype.card_fun]
  have hcs : sel.card = s :=
    card_selected (lexKey a d) (lexKey_inj a d) (hat X) s (by rw [hcardG]; exact hsN.le)
  set B := Omega X τ \ S with hB
  rw [← Finset.sum_inter_add_sum_sdiff B sel]
  have h1 : ∑ f ∈ B ∩ sel, ‖hat X f‖ ^ 2 ≤ s * τ ^ 2 / 4 := by
    calc ∑ f ∈ B ∩ sel, ‖hat X f‖ ^ 2 ≤ ∑ f ∈ B ∩ sel, τ ^ 2 / 4 := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hfS : f ∉ S := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hf).1).2
          have : ‖hat X f‖ < τ / 2 := by
            by_contra hc; exact hfS (hheavy f (not_lt.1 hc))
          nlinarith [norm_nonneg (hat X f)]
      _ = ((B ∩ sel).card : ℝ) * (τ ^ 2 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ s * (τ ^ 2 / 4) := by
          have : (B ∩ sel).card ≤ s := hcs ▸ Finset.card_le_card Finset.inter_subset_right
          have : ((B ∩ sel).card : ℝ) ≤ s := by exact_mod_cast this
          have : 0 ≤ τ ^ 2 / 4 := by positivity
          nlinarith
      _ = _ := by ring
  have hsig : sigma (lexKey a d) s (hat X) ^ 2 = ∑ f, ‖(hat X - Hk (lexKey a d) s (hat X)) f‖ ^ 2 :=
    l2_sq _
  have h2 : ∑ f ∈ B \ sel, ‖hat X f‖ ^ 2 ≤ s * τ ^ 2 := by
    refine le_trans ?_ h33
    rw [hsig]
    calc ∑ f ∈ B \ sel, ‖hat X f‖ ^ 2
        = ∑ f ∈ B \ sel, ‖(hat X - Hk (lexKey a d) s (hat X)) f‖ ^ 2 := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hf' : f ∉ sel := (Finset.mem_sdiff.1 hf).2
          simp [Hk, ← hsel, hf']
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  linarith

lemma energy_bound (hs : 2 ≤ s) (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 < τ) (X : G a d → ℂ)
    (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2) {n : ℕ} (U : Fin n → G a d)
    (hU : LSGood X U s τ) (S : Finset (G a d))
    (hSΩ : S ⊆ Omega X τ) (hheavy : ∀ f, τ / 2 ≤ ‖hat X f‖ → f ∈ S) :
    l2 (hat X - fit X U S) ^ 2 ≤ 64 * bls ^ 2 * (s * τ ^ 2) := by
  obtain ⟨_, _, _, h4, h5⟩ := hU S hSΩ
  have hnn : 0 ≤ l2 (hat X - fit X U S) := Real.sqrt_nonneg _
  have h6 : l2 (hat X - fit X U S) ^ 2 ≤ Mval X U S (Real.sqrt s * τ) ^ 2 :=
    pow_le_pow_left₀ hnn h4 2
  have h7 := NonadaptiveSFT.Dev.Lemma16.l2_restrict_sq (hat X) (Omega X τ \ S)
  have h8 := tail_energy hs hsN τ hτ X h33 S hheavy
  have h9 : (Real.sqrt s * τ) ^ 2 = s * τ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hb : bls ^ 2 = 255 / 4 := NonadaptiveSFT.Dev.Lemma16.bls_sq
  rw [h9] at h5
  have : 0 ≤ s * τ ^ 2 := by positivity
  nlinarith


/-! ### Variance and mean of the single sample -/

lemma sum_sq_sub (g : G a d → ℂ) (x : ℂ) (hx : ∑ t, g t = (2 : ℂ) ^ (a * d) * x) :
    ∑ t, ‖g t - x‖ ^ 2 = ∑ t, ‖g t‖ ^ 2 - (2 : ℝ) ^ (a * d) * ‖x‖ ^ 2 := by
  have h1 : ∀ t, ‖g t - x‖ ^ 2 = ‖g t‖ ^ 2 + ‖x‖ ^ 2 - 2 * (g t * (starRingEnd ℂ) x).re := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.sum_mul, hx]
  have : ((2 : ℂ) ^ (a * d) * x * (starRingEnd ℂ) x).re = (2 : ℝ) ^ (a * d) * ‖x‖ ^ 2 := by
    rw [mul_assoc, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    have : ((2 : ℂ) ^ (a * d)) = (((2 : ℝ) ^ (a * d) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  simp
  ring

lemma sum_norm_g (X : G a d → ℂ) {n : ℕ} (U : Fin n → G a d) (S : Finset (G a d)) (f : G a d) :
    ∑ t, ‖residual X U S t * (starRingEnd ℂ) (chi f t)‖ ^ 2
      = (2 : ℝ) ^ (a * d) * l2 (hat X - fit X U S) ^ 2 := by
  have : ∀ t, ‖residual X U S t * (starRingEnd ℂ) (chi f t)‖ = ‖residual X U S t‖ := by
    intro t; rw [norm_mul, Complex.norm_conj, norm_chi, mul_one]
  simp_rw [this]
  rw [parseval, NonadaptiveSFT.Dev.Lemma16.l2_sq, hat_residual]

lemma rc_odd (s : ℕ) : Odd (rc s) := ⟨Nat.clog 2 (510 * s), by unfold rc; ring⟩

lemma vc_ge (hs : 2 ≤ s) : 16384 * bls ^ 2 * (s : ℝ) ≤ (vc s : ℝ) := Nat.le_ceil _

lemma vc_pos (hs : 2 ≤ s) : 1 ≤ vc s := by
  have h := vc_ge hs
  rw [NonadaptiveSFT.Dev.Lemma16.bls_sq] at h
  have : (1 : ℝ) ≤ (vc s : ℝ) := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  exact_mod_cast this

lemma per_f (hs : 2 ≤ s) (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 < τ) (X : G a d → ℂ)
    (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2)
    (U : Fin (nls s) → G a d) (hU : LSGood X U s τ) (S : Finset (G a d))
    (hSΩ : S ⊆ Omega X τ) (hheavy : ∀ f, τ / 2 ≤ ‖hat X f‖ → f ∈ S) (f : G a d) (hf : f ∈ S) :
    (mu a d (rc s * vc s) {ω | τ / 4 ≤ ‖finalEstimate X U s S ω f - hat X f‖}).toReal
      ≤ 1 / (8 * 510 * s) := by
  classical
  set g : G a d → ℂ := fun t => residual X U S t * (starRingEnd ℂ) (chi f t) with hg
  set x : ℂ := (hat X - fit X U S) f with hxdef
  have hN : (2 : ℂ) ^ (a * d) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hNr : (0 : ℝ) < (2 : ℝ) ^ (a * d) := by positivity
  have hsum : ∑ t, g t = (2 : ℂ) ^ (a * d) * x := by
    have : hat (residual X U S) f = x := by rw [hat_residual]
    unfold hat at this
    rw [← this]; field_simp; rfl
  have hmean : ∫ t, g t ∂(unif a d) = x := by
    rw [integral_unif, hsum]; field_simp
  have hE := energy_bound hs hsN τ hτ X h33 U hU S hSΩ hheavy
  have hvar : ∫ t, ‖g t - x‖ ^ 2 ∂(unif a d) ≤ 64 * bls ^ 2 * (s * τ ^ 2) := by
    rw [integral_unif_real, sum_sq_sub g x hsum, sum_norm_g]
    have : 0 ≤ (2 : ℝ) ^ (a * d) * ‖x‖ ^ 2 := by positivity
    have h2 : (1 / (2 : ℝ) ^ (a * d)) * ((2 : ℝ) ^ (a * d) * l2 (hat X - fit X U S) ^ 2 -
        (2 : ℝ) ^ (a * d) * ‖x‖ ^ 2) ≤ l2 (hat X - fit X U S) ^ 2 := by
      have : (1 / (2 : ℝ) ^ (a * d)) * ((2 : ℝ) ^ (a * d) * l2 (hat X - fit X U S) ^ 2 -
        (2 : ℝ) ^ (a * d) * ‖x‖ ^ 2) = l2 (hat X - fit X U S) ^ 2 - ‖x‖ ^ 2 := by
        field_simp
      rw [this]; nlinarith [sq_nonneg ‖x‖]
    linarith
  set n := rc s * vc s with hn
  set ν : ℝ := 64 * bls ^ 2 * (s * τ ^ 2) with hν
  have hν0 : 0 ≤ ν := by positivity
  set w : ℝ := τ / (4 * Real.sqrt 2) with hw
  have hw0 : 0 < w := by positivity
  have hsq2 : Real.sqrt 2 * w = τ / 4 := by
    rw [hw]; field_simp
  have hw2 : w ^ 2 = τ ^ 2 / 32 := by
    rw [hw, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hv := vc_pos hs
  set ξ : Fin (rc s) × Fin (vc s) → (Fin n → G a d) → ℂ :=
    fun ib ω => g (ω (finProdFinEquiv ib)) with hξ
  have hind : iIndepFun ξ (mu a d n) := by
    have h0 : iIndepFun (fun (j : Fin n) (ω : Fin n → G a d) => g (ω j)) (mu a d n) :=
      iIndepFun_pi (μ := fun _ : Fin n => unif a d) (X := fun _ => g)
        (fun _ => (Measurable.of_discrete).aemeasurable)
    exact h0.precomp (g := finProdFinEquiv) finProdFinEquiv.injective
  have key := (NonadaptiveSFT.chk_lemma_5 (mu a d n) (rc s) (rc_odd s)).2 x ν w hν0 hw0 (vc s) hv ξ
    (fun _ => Measurable.of_discrete) hind (fun _ => Integrable.of_finite)
    (fun ib => by rw [hξ]; simp only; rw [integral_coord g, hmean])
    (fun _ => Integrable.of_finite)
    (fun ib => by
      rw [hξ]; simp only
      rw [integral_coord (fun t => ‖g t - x‖ ^ 2), ]
      exact hvar)
  simp only at key
  -- identify the event
  have hset : {ω : Fin n → G a d | τ / 4 ≤ ‖finalEstimate X U s S ω f - hat X f‖} =
      {ω | Real.sqrt 2 * w ≤ ‖cmedian (fun i : Fin (rc s) =>
        (1 / (vc s : ℂ)) * ∑ b, ξ (i, b) ω) - x‖} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [hsq2]
    have : finalEstimate X U s S ω f - hat X f = cmedian (fun i : Fin (rc s) =>
        (1 / (vc s : ℂ)) * ∑ b, ξ (i, b) ω) - x := by
      unfold finalEstimate
      rw [if_pos hf]
      simp only [hxdef, Pi.sub_apply, hξ, hg]
      ring
    rw [this]
  rw [hset]
  refine le_trans key.1 (le_trans key.2 ?_)
  -- numerics
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hbls : bls ^ 2 = 255 / 4 := NonadaptiveSFT.Dev.Lemma16.bls_sq
  have hvge := vc_ge hs
  have hvpos : (0 : ℝ) < (vc s : ℝ) := by exact_mod_cast hv
  have hp : min 1 (ν / ((vc s : ℝ) * w ^ 2)) ≤ 1 / 8 := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_iff₀ (by positivity), hw2, hν]
    rw [hbls] at hvge ⊢
    have : 0 < τ ^ 2 := by positivity
    nlinarith [mul_pos hs0 this]
  have hp0 : 0 ≤ min 1 (ν / ((vc s : ℝ) * w ^ 2)) := le_min zero_le_one (by positivity)
  have hm : (rc s + 1) / 2 = Nat.clog 2 (510 * s) + 1 := by unfold rc; omega
  rw [hm]
  have h4 : (4 * min 1 (ν / ((vc s : ℝ) * w ^ 2))) ^ (Nat.clog 2 (510 * s) + 1)
      ≤ (1 / 2 : ℝ) ^ (Nat.clog 2 (510 * s) + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h5 : (510 * s : ℝ) ≤ 2 ^ Nat.clog 2 (510 * s) := by exact_mod_cast Nat.le_pow_clog (by norm_num) (510 * s)
  have h6 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 (510 * s) + 1) = 1 / (8 * 2 ^ Nat.clog 2 (510 * s)) := by
    rw [pow_succ, one_div_pow]; field_simp; ring
  calc (1 / 4 : ℝ) * (4 * min 1 (ν / ((vc s : ℝ) * w ^ 2))) ^ (Nat.clog 2 (510 * s) + 1)
      ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 (510 * s) + 1) := by linarith
    _ = 1 / (8 * 2 ^ Nat.clog 2 (510 * s)) := h6
    _ ≤ 1 / (8 * 510 * s) := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith

end NonadaptiveSFT.Dev.Lemma20


namespace NonadaptiveSFT

open NonadaptiveSFT.Dev.Lemma20

theorem chk_lemma_20 (a d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) (s : ℕ) (hs : 2 ≤ s)
    (hsN : s < 2 ^ (a * d)) (τ : ℝ) (hτ : 0 < τ) (X : G a d → ℂ)
    (h33 : sigma (lexKey a d) s (hat X) ^ 2 ≤ s * τ ^ 2)
    (U : Fin (nls s) → G a d) (hU : LSGood X U s τ) (S : Finset (G a d))
    (hSΩ : S ⊆ Omega X τ) (hheavy : ∀ f, τ / 2 ≤ ‖hat X f‖ → f ∈ S) :
    1 - (1 / 30) / 8 ≤ sampleProb (rc s * vc s) (fun pts =>
      suppCard (finalEstimate X U s S pts) < 17 * s ∧
      linf (hat X - finalEstimate X U s S pts) < τ / 2) := by
  classical
  rw [sampleProb_eq]
  set n := rc s * vc s with hn
  set Good : Set (Fin n → G a d) := {ω | suppCard (finalEstimate X U s S ω) < 17 * s ∧
      linf (hat X - finalEstimate X U s S ω) < τ / 2} with hGood
  set B : G a d → Set (Fin n → G a d) :=
    fun f => {ω | τ / 4 ≤ ‖finalEstimate X U s S ω f - hat X f‖} with hB
  have hcardS : (S.card : ℝ) < 17 * s := by
    have h1 := NonadaptiveSFT.Dev.Lemma16.card_Omega a d s hs hsN τ hτ.le X h33
    have h2 : (S.card : ℝ) ≤ (Omega X τ).card := by exact_mod_cast Finset.card_le_card hSΩ
    linarith
  have hsub : Goodᶜ ⊆ ⋃ f ∈ S, B f := by
    intro ω hω
    by_contra hcon
    apply hω
    simp only [Set.mem_iUnion, not_exists, hB, Set.mem_setOf_eq, not_le] at hcon
    have hS : ∀ f ∈ S, ‖finalEstimate X U s S ω f - hat X f‖ < τ / 4 := fun f hf => hcon f hf
    have hout : ∀ f, f ∉ S → finalEstimate X U s S ω f = 0 := by
      intro f hf; unfold finalEstimate; rw [if_neg hf]
    refine ⟨?_, ?_⟩
    · have : suppCard (finalEstimate X U s S ω) ≤ S.card := by
        unfold suppCard
        apply Finset.card_le_card
        intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        by_contra hfS
        exact hf (hout f hfS)
      have : (suppCard (finalEstimate X U s S ω) : ℝ) < 17 * s :=
        lt_of_le_of_lt (by exact_mod_cast this) hcardS
      exact_mod_cast this
    · unfold linf
      have hpos : (⊥ : NNReal) < (τ / 2).toNNReal := by
        simpa using (show 0 < τ / 2 by positivity)
      have : (Finset.univ.sup fun i => ‖(hat X - finalEstimate X U s S ω) i‖₊ : NNReal)
          < (τ / 2).toNNReal := by
        rw [Finset.sup_lt_iff hpos]
        intro f _
        rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
        by_cases hf : f ∈ S
        · have := hS f hf
          rw [Pi.sub_apply, norm_sub_rev]
          linarith
        · rw [Pi.sub_apply, hout f hf, sub_zero]
          by_contra hc
          exact hf (hheavy f (not_lt.1 hc))
      have h2 := NNReal.coe_lt_coe.2 this
      rwa [Real.coe_toNNReal _ (by positivity)] at h2
  have hmeasG : MeasurableSet Good := (Set.toFinite _).measurableSet
  have hprob := probReal_compl_eq_one_sub (μ := mu a d n) hmeasG
  have h1 : (mu a d n).real Goodᶜ ≤ ∑ f ∈ S, (mu a d n).real (B f) :=
    le_trans (measureReal_mono hsub (measure_ne_top _ _)) (measureReal_biUnion_finset_le S B)
  have h2 : ∑ f ∈ S, (mu a d n).real (B f) ≤ ∑ f ∈ S, (1 / (8 * 510 * s) : ℝ) :=
    Finset.sum_le_sum fun f hf =>
      per_f hs hsN τ hτ X h33 U hU S hSΩ hheavy f hf
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h3 : (S.card : ℝ) * (1 / (8 * 510 * s)) ≤ 1 / 240 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have : (mu a d n).real Good = (mu a d n Good).toReal := rfl
  rw [← this]
  linarith

end NonadaptiveSFT
end

theorem solution : type_of% @NonadaptiveSFT.chk_lemma_20 := @NonadaptiveSFT.chk_lemma_20
