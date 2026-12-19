-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.typicalSequenceMass
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:46:17.988084+00:00
-- url     : https://prove2.me/submissions/6143c525-6ee9-49d0-b282-7ba9debda5c4

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

namespace TypicalTail

def mgf (P D : L → ℝ) (t : ℝ) := ∑ i, P i * Real.exp (t * D i)

theorem tilt (P D : L → ℝ) (hn : ∑ i, P i = 1)
    (h : ∑ i, P i * D i < 0) : ∃ t : ℝ, 0 < t ∧ mgf P D t < 1 := by
  have hd : HasDerivAt (mgf P D) (∑ i, P i * D i) 0 := by
    apply HasDerivAt.fun_sum (A := fun i t => P i * Real.exp (t * D i))
    intro i _
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (D i)).exp.const_mul (P i))
  obtain ⟨t,ht,hs⟩ := (eventually_mem_nhdsWithin.and
    (hd.tendsto_slope_zero_right.eventually (gt_mem_nhds h))).exists
  change 0 < t at ht
  change t⁻¹ * (mgf P D (0 + t) - mgf P D 0) < 0 at hs
  rw [zero_add,show mgf P D 0 = 1 by simp [mgf,hn]] at hs
  exact ⟨t,ht,sub_neg.mp (lt_of_not_ge fun hh =>
    (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.le) hh)) hs)⟩

def term (P D : L → ℝ) (t : ℝ) {n : ℕ} (w : Fin n → L) :=
  wordProbability P w * Real.exp (t * ∑ j, D (w j))

theorem total (P D : L → ℝ) (t : ℝ) (n : ℕ) :
    (∑ w : Fin n → L, term P D t w) = mgf P D t ^ n := by
  have h := (Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun _ i => P i * Real.exp (t * D i))).symm
  simpa only [term,wordProbability,Finset.mul_sum,Real.exp_sum,mgf,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

end TypicalTail

open TypicalTail

theorem solution [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      1 - 2 * Real.exp (-(n : ℝ) * psi) < weakTypicalMass P epsilon n := by
  let H := shannon P
  let A := fun i => -Real.logb 2 (P i) - (H + epsilon)
  let B := fun i => (H - epsilon) + Real.logb 2 (P i)
  have ha : ∑ i, P i * A i < 0 := by
    simp only [A,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  have hb : ∑ i, P i * B i < 0 := by
    simp only [B,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  obtain ⟨s,hs,hs'⟩ := tilt P A hsum ha
  obtain ⟨t,ht,ht'⟩ := tilt P B hsum hb
  have hn0 (D : L → ℝ) (u : ℝ) : 0 ≤ mgf P D u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (Real.exp_pos _).le
  let r := (1 + max (mgf P A s) (mgf P B t)) / 2
  have hr : 0 < r := by
    have := le_trans (hn0 A s) (le_max_left (mgf P A s) (mgf P B t))
    unfold r
    linarith
  have hm := max_lt hs' ht'
  have hmr : max (mgf P A s) (mgf P B t) < r := by unfold r; linarith
  refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr (by unfold r; linarith)),?_⟩
  intro n hn
  let T := weakTypicalWords P epsilon n
  have bound (w : Fin n → L) : wordProbability P w ≤
      (if w ∈ T then wordProbability P w else 0) + term P A s w + term P B t w := by
    have hw : 0 ≤ wordProbability P w := Finset.prod_nonneg fun i _ => hP (w i)
    have hterm (D : L → ℝ) (u : ℝ) : 0 ≤ term P D u w :=
      mul_nonneg hw (Real.exp_pos _).le
    have hbig (D : L → ℝ) (u : ℝ) (hu : 0 < u) (hd : 0 < ∑ j, D (w j)) :
        wordProbability P w ≤ term P D u w :=
      le_mul_of_one_le_right hw (Real.one_le_exp_iff.mpr (mul_pos hu hd).le)
    split
    · exact le_trans (le_add_of_nonneg_right (hterm A s)) (le_add_of_nonneg_right (hterm B t))
    rename_i hout
    rw [zero_add]
    rcases hw.eq_or_lt with hz|hp
    · exact hz.ge.trans (add_nonneg (hterm A s) (hterm B t))
    by_cases h1 : 0 < ∑ j, A (w j)
    · exact (hbig A s hs h1).trans (le_add_of_nonneg_right (hterm B t))
    by_cases h2 : 0 < ∑ j, B (w j)
    · exact (hbig B t ht h2).trans (le_add_of_nonneg_left (hterm A s))
    exfalso
    apply hout
    simp only [A,B,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,not_lt] at h1 h2
    have hl : Real.logb 2 (wordProbability P w) = ∑ j, Real.logb 2 (P (w j)) :=
      Real.logb_prod _ _ (Finset.prod_ne_zero_iff.mp hp.ne')
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · by_contra! h
      have hlt := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hp h
      rw [hl,Real.logb_rpow (by norm_num) (by norm_num)] at hlt
      unfold H at h1
      linarith
    · apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mp
      rw [hl]
      unfold H at h2
      linarith
  have hsumw : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)
  rw [hsumw,Finset.sum_add_distrib,Finset.sum_add_distrib,total,total,← Finset.sum_filter,
    show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp] at hall
  have ha' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).1 (hn0 A s) hn.ne'
  have hb' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).2 (hn0 B t) hn.ne'
  rw [neg_mul_neg,Real.exp_nat_mul,Real.exp_log hr]
  change 1 - 2 * r ^ n < ∑ w ∈ T, wordProbability P w
  linarith

end
