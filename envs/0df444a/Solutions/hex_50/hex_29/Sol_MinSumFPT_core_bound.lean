-- Prove2me | solution 1 for MinSumFPT.core_bound
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T06:56:07.745409+00:00
-- url     : https://prove2.me/submissions/75e7c18d-7ff4-4e7b-8e7f-3eade5180b05

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_0a.hex_03.Def_MinSumFPT_Delta

open MinSumFPT

/-!
# Outline of `core_bound`

Method: **Markov's inequality** for the distances `f(x) = ‖e_x − µ_C‖_{W₁}` to the centroid
(paper §2.1).  `Δ_C = (1/|C|)·∑_{x∈C} f(x)` (definition of `Delta`) and
`core_α(C) = {x ∈ C : f(x) ≤ α·Δ_C}` (definition of `core`).  The only property of `d` used is
`0 ≤ f(x)` (the transportation norm is nonnegative for a nonnegative `d`).  `α > 1` is used only
at the very end to get `1 − α⁻¹ < 1`.

`|core| > (1−α⁻¹)|C|`  ⟺  with `bad = {x∈C : f(x) > α·Δ_C} = C \ core` (the complement of `core`
in `C`),  `|C| − |bad| > (1−α⁻¹)|C|`  ⟺  `|bad| < α⁻¹·|C|`.  We prove the last.
-/

namespace P2MHole01_f87ffde2
theorem solution {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (d : ι → ι → ℝ)
  (hdnn : ∀ (i j : ι), (0 : ℝ) ≤ d i j) (z : ι → ℝ) : (0 : ℝ) ≤ PerturbedWF.transNorm d z := by
  unfold PerturbedWF.transNorm
  by_cases hne : {c : ℝ | ∃ F : ι → ι → ℝ, (∀ i j, 0 ≤ F i j) ∧
      z = ∑ i : ι, ∑ j : ι, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) ∧
      c = ∑ i : ι, ∑ j : ι, d i j * F i j}.Nonempty
  · apply le_csInf
    · exact hne
    · intro c hc
      obtain ⟨F, hFnn, _, hceq⟩ := hc
      rw [hceq]
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hdnn i j) (hFnn i j)))
  · have hempty : {c : ℝ | ∃ F : ι → ι → ℝ, (∀ i j, 0 ≤ F i j) ∧
        z = ∑ i : ι, ∑ j : ι, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) ∧
        c = ∑ i : ι, ∑ j : ι, d i j * F i j} = ∅ := by
      ext c
      constructor
      · intro hc
        exact hne ⟨c, hc⟩
      · intro he
        contradiction
    rw [hempty]
    simp
end P2MHole01_f87ffde2

/-- **Step 1**: the transportation norm is nonnegative when `d` is.  Every member of the `sInf`
set is a sum `∑ d(i,j)·F(i,j) ≥ 0`, so the infimum is `≥ 0` (the set is empty: `sInf ∅ = 0`). -/
-- riskiest
lemma transNorm_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hdnn : ∀ i j, 0 ≤ d i j) (z : ι → ℝ) : 0 ≤ PerturbedWF.transNorm d z := by
  (first | exact P2MHole01_f87ffde2.solution d hdnn z | (apply P2MHole01_f87ffde2.solution <;> assumption))

namespace P2MHole02_b406e1bc
theorem solution {ι : Type} [inst : DecidableEq ι] {s t : Finset ι} (f : ι → ℝ) (hsub : t ⊆ s)
  (hnn : ∀ i ∈ s, (0 : ℝ) ≤ f i) : ∑ i ∈ t, f i ≤ ∑ i ∈ s, f i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i a _ => hnn i a
end P2MHole02_b406e1bc

/-- **Step 2**: summing a nonnegative function over a subset stays below the sum over the set. -/
lemma sum_sub_le {ι : Type} [DecidableEq ι] {s t : Finset ι} (f : ι → ℝ)
    (hsub : t ⊆ s) (hnn : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ t, f i ≤ ∑ i ∈ s, f i := by
  (first | exact P2MHole02_b406e1bc.solution f hsub hnn | (apply P2MHole02_b406e1bc.solution <;> assumption))

namespace P2MHole03_d2d1232d
theorem solution {ι : Type} [inst : DecidableEq ι] {s : Finset ι} (f : ι → ℝ) (c : ℝ) (hne : s.Nonempty)
  (hgt : ∀ i ∈ s, c < f i) : ↑s.card * c < ∑ i ∈ s, f i := by
  have hsum : ∑ i ∈ s, c = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum]
  exact Finset.sum_lt_sum_of_nonempty hne hgt
end P2MHole03_d2d1232d

/-- **Step 3**: on a nonempty set where every value exceeds `c`, the sum exceeds `|s|·c`
(the core of Markov's inequality). -/
lemma sum_gt_card_mul {ι : Type} [DecidableEq ι] {s : Finset ι} (f : ι → ℝ) (c : ℝ)
    (hne : s.Nonempty) (hgt : ∀ i ∈ s, c < f i) : (s.card : ℝ) * c < ∑ i ∈ s, f i := by
  (first | exact P2MHole03_d2d1232d.solution f c hne hgt | (apply P2MHole03_d2d1232d.solution <;> assumption))

namespace P2MHole04_88c2c3e4
theorem solution {ι : Type} [inst : DecidableEq ι] {s t : Finset ι} (f : ι → ℝ) (hsub : t ⊆ s)
  (hsne : s.Nonempty) (tne : t.Nonempty) (hnn : ∀ i ∈ s, (0 : ℝ) ≤ f i) (hgt : ∀ i ∈ t, (0 : ℝ) < f i) :
  (0 : ℝ) < (1 : ℝ) / ↑s.card * ∑ i ∈ s, f i := by
  have hpos : (0 : ℝ) < 1 / ↑s.card :=
    div_pos (by norm_num) (Nat.cast_pos.mpr (Finset.card_pos.mpr hsne))
  obtain ⟨i, hi⟩ := tne
  have hmem : i ∈ s := hsub hi
  have hsum : (0 : ℝ) < ∑ j ∈ s, f j := by
    exact lt_of_lt_of_le (hgt i hi) (Finset.single_le_sum (fun j hj => hnn j hj) hmem)
  exact mul_pos hpos hsum
end P2MHole04_88c2c3e4

/-- **Step 4**: if some points of a nonempty set have strictly positive value and all points have
nonnegative value, then the (unweighted) average over the whole set is positive. -/
lemma avg_pos {ι : Type} [DecidableEq ι] {s t : Finset ι} (f : ι → ℝ)
    (hsub : t ⊆ s) (hsne : s.Nonempty) (tne : t.Nonempty)
    (hnn : ∀ i ∈ s, 0 ≤ f i) (hgt : ∀ i ∈ t, 0 < f i) :
    0 < (1 / (s.card : ℝ)) * ∑ i ∈ s, f i := by
  (first | exact P2MHole04_88c2c3e4.solution f hsub hsne tne hnn hgt | (apply P2MHole04_88c2c3e4.solution <;> assumption))

namespace P2MHole05_65179ad2
theorem solution (α m a b : ℝ) (hα : (1 : ℝ) < α) (hm : (0 : ℝ) < m) (h : a * (α * m) < b * m) :
  a < b * α⁻¹ := by
  have hαpos : 0 < α := by linarith
  rw [← div_eq_mul_inv]
  rw [lt_div_iff₀ hαpos]
  nlinarith
end P2MHole05_65179ad2

/-- **Step 5**: from `|bad|·(α·m) < |C|·m` with `0 < m` and `1 < α`, get `|bad| < |C|·α⁻¹`. -/
lemma mult_div_lt (α m a b : ℝ) (hα : 1 < α) (hm : 0 < m) (h : a * (α * m) < b * m) :
    a < b * α⁻¹ := by
  (first | exact P2MHole05_65179ad2.solution α m a b hα hm h | (apply P2MHole05_65179ad2.solution <;> assumption))

/-- §2.1, the core bound (Karthik C. S.–Lee–Rabani–Schwiegelshohn–Zhou, *A Fixed Parameter Sublinear Time Approximation Scheme for Metric Min-Sum Clustering*, arXiv:2610.15148 (held version of November 2, 2026, sha256 12e81235…), §2.1, p.8): for `α > 1` and a nonempty cluster `C`,
`core_α(C) = {x ∈ C : ‖e_x − µ_C‖_{W₁} ≤ α ⋅ Δ_C}` has `|core_α(C)| > (1 − α⁻¹) ⋅ |C|`. -/
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (α : ℝ) (hα : 1 < α) (C : Finset (Fin n)) (hC : C.Nonempty) :
    (1 - α⁻¹) * (C.card : ℝ) < ((core d α C).card : ℝ) := by
  -- Markov's inequality applied to f(x) = ‖e_x − µ_C‖_{W₁} on the cluster C.
  let f : Fin n → ℝ := fun x => PerturbedWF.transNorm d (unitVec x - centroid C)
  -- (0) the distances are nonnegative on C (only `0 ≤ d` is used, via `hd.2.1`).
  have hf : ∀ x ∈ C, 0 ≤ f x := fun x _ => transNorm_nonneg d hd.2.1 _
  have hsumC_nonneg : 0 ≤ ∑ x ∈ C, f x := Finset.sum_nonneg hf
  have hcardpos : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  let m := Delta d C
  -- m = Δ_C = (1/|C|)·∑_{x∈C} f x.
  have hmc : m = (1 / (C.card : ℝ)) * ∑ x ∈ C, f x := by simp [m, Delta, f]
  have hm_nonneg : 0 ≤ m := by
    have hinv : 0 ≤ 1 / (C.card : ℝ) := div_nonneg zero_le_one (le_of_lt hcardpos)
    simpa [m, Delta, f] using mul_nonneg hinv hsumC_nonneg
  have hmα : 0 ≤ α * m := mul_nonneg (le_trans zero_le_one (le_of_lt hα)) hm_nonneg
  -- bad = C \ core_α(C): the points whose distance exceeds α·Δ_C.
  let bad := C.filter (fun x => f x > α * m)
  have hbad_mem : ∀ x ∈ bad, f x > α * m := fun x hx => (Finset.mem_filter.mp hx).2
  have hbad_sub : bad ⊆ C := Finset.filter_subset (fun x => f x > α * m) C
  have hbad_pos : ∀ x ∈ bad, 0 < f x := fun x hx => lt_of_le_of_lt hmα (hbad_mem x hx)
  -- Case split: either there is a bad point or not.
  by_cases hbne : bad.Nonempty
  · -- Markov: |bad|·(α·m) < ∑_{bad} f ≤ ∑_{C} f = |C|·m, with 0 < m.
    have hbadsum : ∑ x ∈ bad, f x ≤ ∑ x ∈ C, f x := sum_sub_le f hbad_sub hf
    have hmark : (bad.card : ℝ) * (α * m) < (C.card : ℝ) * m := by
      calc
        (bad.card : ℝ) * (α * m) < ∑ x ∈ bad, f x :=
            sum_gt_card_mul f (α * m) hbne (fun x hx => hbad_mem x hx)
        _ ≤ ∑ x ∈ C, f x := hbadsum
        _ = (C.card : ℝ) * m := by rw [hmc]; field_simp [hcardpos]
    have hm : 0 < m := by simpa [hmc] using (avg_pos f hbad_sub hC hbne hf hbad_pos)
    have hcard : (bad.card : ℝ) < (C.card : ℝ) * α⁻¹ := mult_div_lt α m _ _ hα hm hmark
    -- The core is C \ bad, so |core| = |C| − |bad|.
    have hcore : core d α C = C \ bad := by
      ext x
      simp [bad, core, f, m, Finset.mem_sdiff, Finset.mem_filter, not_lt]
      tauto
    have hcorecard : ((core d α C).card : ℝ) = (C.card : ℝ) - (bad.card : ℝ) := by
      rw [hcore]
      have h2 : bad.card ≤ C.card := Finset.card_le_card hbad_sub
      norm_cast
      rw [Finset.card_sdiff]
      simp [Finset.inter_comm, Finset.inter_eq_right.mpr hbad_sub]
    have hlhs : (1 - α⁻¹) * (C.card : ℝ) = (C.card : ℝ) - (C.card : ℝ) * α⁻¹ := by ring
    rw [hcorecard, hlhs]
    linarith [hcard]
  · -- No bad point: core = C, so |core| = |C| > (1−α⁻¹)·|C|.
    have hbad : bad = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbne
    have hcore : core d α C = C \ bad := by
      ext x
      simp [bad, core, f, m, Finset.mem_sdiff, Finset.mem_filter, not_lt]
      tauto
    have hcorecard : ((core d α C).card : ℝ) = (C.card : ℝ) := by
      rw [hcore, hbad]
      simp
    have hlhs : (1 - α⁻¹) * (C.card : ℝ) = (C.card : ℝ) - (C.card : ℝ) * α⁻¹ := by ring
    rw [hcorecard, hlhs]
    exact sub_lt_self (C.card : ℝ) (mul_pos hcardpos (inv_pos.mpr (lt_trans zero_lt_one hα)))
