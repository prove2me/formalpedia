-- Prove2me | solution 1 for DuelingMultiPieces.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:15:10.979407+00:00
-- url     : https://prove2.me/submissions/84848915-7d1e-49f9-a381-216f836d1f0a

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

lemma cutPt_zero {k : ℕ} (x : Fin k → ℝ) : cutPt x 0 = 0 := by simp [cutPt]

lemma cutPt_of_gt {k : ℕ} (x : Fin k → ℝ) {i : ℕ} (h : k < i) : cutPt x i = 1 := by
  unfold cutPt; rw [dif_neg (by omega), dif_neg (by omega)]

lemma cutPt_succ_le {k : ℕ} (x : CutVec k) (i : ℕ) : cutPt x.1 i ≤ cutPt x.1 (i + 1) := by
  obtain ⟨hmono, hmem⟩ := x.2
  unfold cutPt
  rw [dif_neg (Nat.succ_ne_zero i)]
  by_cases h0 : i = 0
  · subst h0; simp only [dite_true]
    split_ifs with h
    · exact (hmem _).1
    · norm_num
  · rw [dif_neg h0]
    by_cases hi : i + 1 ≤ k
    · rw [dif_pos hi, dif_pos (by omega)]
      apply hmono
      simp only [Fin.mk_le_mk]; omega
    · rw [dif_neg hi]
      split_ifs with h
      · exact (hmem _).2
      · rfl

lemma cutPt_mono {k : ℕ} (x : CutVec k) : Monotone (cutPt x.1) :=
  monotone_nat_of_le_succ (cutPt_succ_le x)

lemma cutPt_mem {k : ℕ} (x : CutVec k) (i : ℕ) : cutPt x.1 i ∈ Icc (0 : ℝ) 1 := by
  unfold cutPt
  split_ifs
  · simp
  · exact x.2.2 _
  · simp

/-- The alternating piece is a.e. equal to the union of half-open intervals. -/
lemma altPiece_ae_eq {k : ℕ} (x : CutVec k) (j : Fin 2) :
    (altPiece x.1 j : Set ℝ) =ᵐ[volume]
      (⋃ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (j : ℕ)),
        Ioc (cutPt x.1 i) (cutPt x.1 (i + 1)) : Set ℝ) := by
  have hfin : (⋃ i ∈ Finset.range (k + 2), ({cutPt x.1 i} : Set ℝ)).Countable :=
    Set.Countable.biUnion (Finset.countable_toSet _) (fun _ _ => countable_singleton _)
  have hnull : volume (⋃ i ∈ Finset.range (k + 2), ({cutPt x.1 i} : Set ℝ)) = 0 :=
    hfin.measure_zero _
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ hnull
    intro t ht
    simp only [altPiece, mem_sdiff, mem_iUnion, mem_Icc, Finset.mem_filter, Finset.mem_range,
      mem_Ioc, exists_prop, not_exists, not_and] at ht
    obtain ⟨⟨i, hik, hij, h1, h2⟩, hn⟩ := ht
    simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range, exists_prop]
    refine ⟨i, by omega, ?_⟩
    by_contra hne
    exact hn i ⟨by omega, hij⟩ (lt_of_le_of_ne h1 (Ne.symm hne)) h2
  · apply measure_mono_null _ (measure_empty (μ := volume))
    intro t ht
    simp only [altPiece, mem_sdiff, mem_iUnion, mem_Icc, Finset.mem_filter, Finset.mem_range,
      mem_Ioc, exists_prop, not_exists, not_and] at ht
    obtain ⟨⟨i, ⟨hik, hij⟩, h1, h2⟩, hn⟩ := ht
    exact absurd (hn i (by omega) hij h1.le) (not_not.2 h2)

lemma pairwise_disjoint_Ioc {k : ℕ} (x : CutVec k) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun i => Ioc (cutPt x.1 i) (cutPt x.1 (i + 1))) := by
  intro i _ i' _ hii'
  rcases lt_or_gt_of_ne hii' with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (cutPt_mono x (by omega))
  · exact (Set.Ioc_disjoint_Ioc_of_le (cutPt_mono x (by omega))).symm

/-- Integral of an integrable-on-`[0,1]` function over a bin of the alternating partition. -/
lemma integral_altPiece {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    ∫ t in altPiece x.1 j, v t =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i % 2 = (j : ℕ)),
        ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t := by
  rw [setIntegral_congr_set (altPiece_ae_eq x j)]
  rw [integral_biUnion_finset _ (fun i _ => measurableSet_Ioc) (pairwise_disjoint_Ioc x _)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le (cutPt_succ_le x i)]
  · intro i _
    apply hv.mono_set
    intro t ht
    exact ⟨le_trans (cutPt_mem x i).1 ht.1.le, le_trans ht.2 (cutPt_mem x (i + 1)).2⟩

lemma intervalIntegrable_cut {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) (i : ℕ) :
    IntervalIntegrable v volume (cutPt x.1 i) (cutPt x.1 (i + 1)) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (cutPt_succ_le x i)]
  apply hv.mono_set
  exact Icc_subset_Icc (cutPt_mem x i).1 (cutPt_mem x (i + 1)).2

/-- The two bins of the alternating partition split the integral over `[0,1]`. -/
lemma integral_altPiece_add {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    (∫ t in altPiece x.1 0, v t) + (∫ t in altPiece x.1 1, v t) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  rw [integral_altPiece x 0 v hv, integral_altPiece x 1 v hv]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1))
    (fun i => i % 2 = ((0 : Fin 2) : ℕ)) (fun i => ∫ t in cutPt x.1 i..cutPt x.1 (i + 1), v t)
  have hfilt : (Finset.range (k + 1)).filter (fun i => ¬ i % 2 = ((0 : Fin 2) : ℕ)) =
      (Finset.range (k + 1)).filter (fun i => i % 2 = ((1 : Fin 2) : ℕ)) := by
    apply Finset.filter_congr
    intro i _
    simp only [Fin.val_zero, Fin.val_one]
    omega
  rw [hfilt] at hsplit
  rw [hsplit, intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => intervalIntegrable_cut x v hv i)]
  rw [cutPt_zero, cutPt_of_gt _ (by omega), intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

lemma pieceValue_add {k : ℕ} (x : CutVec k) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 0) + pieceValue v (altPiece x.1 1) =
      ∫ t in Icc (0 : ℝ) 1, v t :=
  integral_altPiece_add x v hv

lemma altPiece_subset {k : ℕ} (x : CutVec k) (j : Fin 2) :
    altPiece x.1 j ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  simp only [altPiece, mem_iUnion, mem_Icc] at ht
  obtain ⟨i, _, _, h1, h2⟩ := ht
  exact ⟨le_trans (cutPt_mem x i).1 h1, le_trans h2 (cutPt_mem x (i + 1)).2⟩

lemma altPiece_measurable {k : ℕ} (x : CutVec k) (j : Fin 2) :
    MeasurableSet (altPiece x.1 j) := by
  unfold altPiece
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_Icc

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### General facts about densities and the k-cut game -/

/-- A cut vector from a monotone sequence `c` with `c 0 = 0`, `c (k+1) = 1`. -/
def mkCut' (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1) :
    CutVec k :=
  ⟨fun m => c (m + 1), fun m m' h => hc (by simp only [Fin.le_def] at h; omega),
    fun m => ⟨by rw [← h0]; exact hc (Nat.zero_le _), by rw [← h1]; exact hc (by omega)⟩⟩

lemma cutPt_mkCut' (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (i : ℕ) (hi : i ≤ k + 1) : cutPt (mkCut' k c hc h0 h1).1 i = c i := by
  unfold cutPt mkCut'
  split_ifs with h h'
  · subst h; exact h0.symm
  · simp only; congr 1; omega
  · have : i = k + 1 := by omega
    subst this; exact h1.symm

lemma integral_mkCut' (k : ℕ) (c : ℕ → ℝ) (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (k + 1) = 1)
    (j : Fin 2) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece (mkCut' k c hc h0 h1).1 j) =
      ∑ i ∈ Finset.range (k + 1), if i % 2 = (j : ℕ) then ∫ t in c i..c (i + 1), v t else 0 := by
  unfold pieceValue
  rw [integral_altPiece _ j v hv, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [cutPt_mkCut' k c hc h0 h1 i (by omega), cutPt_mkCut' k c hc h0 h1 (i + 1) (by omega)]

lemma pv_add_rev' {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece x.1 j) + pieceValue v (altPiece x.1 j.rev) =
      ∫ t in Icc (0 : ℝ) 1, v t := by
  fin_cases j
  · exact pieceValue_add x v hv
  · rw [add_comm]; exact pieceValue_add x v hv

lemma pv_nonneg_of {k : ℕ} (x : CutVec k) (j : Fin 2) (v : ℝ → ℝ)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t) : 0 ≤ pieceValue v (altPiece x.1 j) := by
  unfold pieceValue
  apply setIntegral_nonneg (altPiece_measurable x j)
  intro t ht
  exact hv t (altPiece_subset x j ht)

/-- The one-cut vector `(p, 1, …, 1)`. -/
def oneCut (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : CutVec k :=
  mkCut' k (fun i => if i = 0 then 0 else if i = 1 then p else 1)
    (by
      apply monotone_nat_of_le_succ
      intro i
      rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h | h | h
      · subst h; simp [hp.1]
      · subst h; simp [hp.2]
      · simp [show i ≠ 0 by omega, show i ≠ 1 by omega])
    (by simp) (by simp; omega)

lemma pv_oneCut (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (v : ℝ → ℝ)
    (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    pieceValue v (altPiece (oneCut k hk p hp).1 0) = ∫ t in (0 : ℝ)..p, v t := by
  unfold oneCut
  rw [integral_mkCut' _ _ _ _ _ 0 v hv, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    by_cases h : i % 2 = ((0 : Fin 2) : ℕ)
    · have h2 : 2 ≤ i := by simp only [Fin.val_zero] at h; omega
      rw [if_pos h]
      rw [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
        if_neg (show i + 1 ≠ 0 by omega), if_neg (show i + 1 ≠ 1 by omega),
        intervalIntegral.integral_same]
    · rw [if_neg h]
  · intro h; simp at h

lemma bdd_stack {k : ℕ} (vA vB : ℝ → ℝ) (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1) :
    BddAbove {u : ℝ | ∃ (a : (kCutGame k).Act) (j : Fin 2),
      pieceValue vB ((kCutGame k).pieces a j) ≤ pieceValue vB ((kCutGame k).pieces a j.rev) ∧
        u = pieceValue vA ((kCutGame k).pieces a j)} := by
  refine ⟨1, ?_⟩
  rintro u ⟨a, j, _, rfl⟩
  have h1 := pv_add_rev' a j vA hvAi
  have h2 := pv_nonneg_of a j.rev vA hvA
  show pieceValue vA (altPiece a.1 j) ≤ 1
  linarith

/-- An element of the Stackelberg set gives a lower bound on the Stackelberg value. -/
lemma le_stackValue {k : ℕ} (vA vB : ℝ → ℝ) (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1)
    (x : CutVec k) (j : Fin 2)
    (hx : pieceValue vB (altPiece x.1 j) ≤ pieceValue vB (altPiece x.1 j.rev)) :
    pieceValue vA (altPiece x.1 j) ≤ stackValue (kCutGame k) vA vB := by
  unfold stackValue
  exact le_csSup (bdd_stack vA vB hvA hvAi htot) ⟨x, j, hx, rfl⟩

/-- Any piece Bob weakly prefers to give away is bounded by the Stackelberg value. -/
lemma stack_lower_oneCut (k : ℕ) (hk : 1 ≤ k) (vA vB : ℝ → ℝ)
    (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1)
    (hvBi : IntegrableOn vB (Icc (0 : ℝ) 1)) (htotB : ∫ t in Icc (0 : ℝ) 1, vB t = 1)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hB : ∫ t in (0 : ℝ)..p, vB t ≤ 1 / 2) :
    ∫ t in (0 : ℝ)..p, vA t ≤ stackValue (kCutGame k) vA vB := by
  have := le_stackValue (k := k) vA vB hvA hvAi htot (oneCut k hk p hp) 0 (by
    have h := pv_add_rev' (oneCut k hk p hp) 0 vB hvBi
    rw [pv_oneCut k hk p hp vB hvBi] at h ⊢
    linarith)
  rwa [pv_oneCut k hk p hp vA hvAi] at this

/-- A myopic Bob strategy for a density. -/
noncomputable def myopicBob (k : ℕ) (v : ℝ → ℝ) : BobStrategy (kCutGame k) :=
  fun _ _ a => by
    classical
    exact if pieceValue v ((kCutGame k).pieces a 1) ≤ pieceValue v ((kCutGame k).pieces a 0)
      then 0 else 1

lemma myopicBob_isMyopic (k : ℕ) (v : ℝ → ℝ) : IsMyopic (kCutGame k) v (myopicBob k v) := by
  intro T h a
  unfold myopicBob
  split_ifs with hh
  · exact hh
  · exact (lt_of_not_ge hh).le

/-- Primitive of a density. -/
lemma continuousOn_prim (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, v t) (Icc (0 : ℝ) 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := v) (a := 0) (b := 1)
    (by rwa [uIcc_of_le zero_le_one])
  rwa [uIcc_of_le zero_le_one] at this

lemma exists_prim_eq (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1))
    (htot : ∫ t in Icc (0 : ℝ) 1, v t = 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..p, v t = y := by
  have h := intermediate_value_Icc zero_le_one (continuousOn_prim v hv)
  have h1 : ∫ t in (0 : ℝ)..1, v t = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]; exact htot
  have : y ∈ Icc (∫ t in (0 : ℝ)..0, v t) (∫ t in (0 : ℝ)..1, v t) := by
    rw [intervalIntegral.integral_same, h1]; exact hy
  obtain ⟨p, hp, hp'⟩ := h this
  exact ⟨p, hp, hp'⟩

lemma ii_of_on (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1)) (a b : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable v volume a b := by
  apply (hv.mono_set _).intervalIntegrable
  exact uIcc_subset_Icc ha hb

lemma prim_mono (v : ℝ → ℝ) (hv : IntegrableOn v (Icc (0 : ℝ) 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t) (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ t in (0 : ℝ)..a, v t ≤ ∫ t in (0 : ℝ)..b, v t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
    (ii_of_on v hv 0 a ⟨le_rfl, zero_le_one⟩ ha) (ii_of_on v hv a b ha hb)]
  have : 0 ≤ ∫ t in a..b, v t := by
    exact intervalIntegral.integral_nonneg hab
      (fun u hu => hpos u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩)
  linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

section Median

variable (vA : ℝ → ℝ) (m : ℝ)

/-- `∫_S (vA/a + b·1_{(m,∞)} vA) = (1/a)·V_A(S) + b·V_A(S ∩ (m,∞))`. -/
lemma pv_step (hAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (a b : ℝ) (S : Set ℝ)
    (_hS : MeasurableSet S) (hS1 : S ⊆ Icc (0 : ℝ) 1) :
    pieceValue (fun x => vA x / a + b * (Ioi m).indicator vA x) S =
      pieceValue vA S / a + b * ∫ x in S ∩ Ioi m, vA x := by
  unfold pieceValue
  have h1 : IntegrableOn vA S := hAi.mono_set hS1
  rw [integral_add (h1.div_const a) ((h1.indicator measurableSet_Ioi).const_mul b),
    integral_div, integral_const_mul, setIntegral_indicator measurableSet_Ioi]

lemma pv_split (hAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (S : Set ℝ)
    (hS1 : S ⊆ Icc (0 : ℝ) 1) :
    pieceValue vA S = (∫ x in S ∩ Ioi m, vA x) + ∫ x in S \ Ioi m, vA x := by
  unfold pieceValue
  rw [integral_inter_add_sdiff measurableSet_Ioi (hAi.mono_set hS1)]

end Median

lemma max_fin2 (f : Fin 2 → ℝ) (b : Fin 2) : max (f 0) (f 1) = max (f b) (f b.rev) := by
  fin_cases b
  · rfl
  · exact max_comm _ _

lemma Icc_integral_eq (v : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ t in Icc a b, v t = ∫ t in a..b, v t := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

end Aux

open Aux in
theorem proposition_9' (k : ℕ) (hk : 2 ≤ k) (β : ℝ) (hβ : β < 1) (δ Δ : ℝ) (hδ : 0 < δ)
    (hδΔ : δ ≤ Δ) (vA : ℝ → ℝ) (hvA : IsDensity δ Δ vA) (SA : AliceStrategy (kCutGame k))
    (hSA : ∀ α : ℝ, α < 1 → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB → ∀ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ c * (T : ℝ) ^ α →
          regA (kCutGame k) vA vB SA SB T ≤ C * (T : ℝ) ^ β) :
    ∃ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB ∧ ∃ C' : ℝ, ∃ c'' : ℝ, 0 < c'' ∧ ∃ T₁ : ℕ,
      ∀ T : ℕ, T₁ ≤ T → ∃ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ β ∧
          c'' * (T : ℝ) ≤ regA (kCutGame k) vA vB SA SB T := by
  obtain ⟨hAi, hAb, hAt⟩ := hvA
  have hk1 : 1 ≤ k := by omega
  have hApos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t := fun t ht => hδ.le.trans (hAb t ht).1
  have hΔ : 0 < Δ := hδ.trans_le hδΔ
  -- Alice's median and two quantiles
  obtain ⟨m, hm, hFm⟩ := exists_prim_eq vA hAi hAt (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨p1, hp1, hFp1⟩ := exists_prim_eq vA hAi hAt (2 / 3) ⟨by norm_num, by norm_num⟩
  obtain ⟨p2, hp2, hFp2⟩ := exists_prim_eq vA hAi hAt (5 / 7) ⟨by norm_num, by norm_num⟩
  have hmp1 : m ≤ p1 := by
    by_contra h
    have := prim_mono vA hAi hApos p1 m hp1 hm (le_of_lt (lt_of_not_ge h))
    linarith
  have hmp2 : m ≤ p2 := by
    by_contra h
    have := prim_mono vA hAi hApos p2 m hp2 hm (le_of_lt (lt_of_not_ge h))
    linarith
  -- the two Bob densities
  set v1 : ℝ → ℝ := fun x => vA x / 2 + 1 * (Ioi m).indicator vA x with hv1
  set v2 : ℝ → ℝ := fun x => vA x / 4 + 3 / 2 * (Ioi m).indicator vA x with hv2
  have hind : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (Ioi m).indicator vA t ∧
      (Ioi m).indicator vA t ≤ vA t := by
    intro t ht
    by_cases h : t ∈ Ioi m
    · rw [indicator_of_mem h]; exact ⟨hApos t ht, le_rfl⟩
    · rw [indicator_of_notMem h]; exact ⟨le_rfl, hApos t ht⟩
  -- the value of `S ∩ (m, ∞)` and of `S \ (m, ∞)`
  have hr_nonneg : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc (0 : ℝ) 1 →
      0 ≤ ∫ x in S ∩ Ioi m, vA x := by
    intro S hS hS1
    apply setIntegral_nonneg (hS.inter measurableSet_Ioi)
    intro t ht; exact hApos t (hS1 ht.1)
  have hIccm : ∫ t in Icc (0 : ℝ) m, vA t = 1 / 2 := by
    rw [Icc_integral_eq vA 0 m hm.1]; exact hFm
  have hl_le : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc (0 : ℝ) 1 →
      ∫ x in S \ Ioi m, vA x ≤ 1 / 2 := by
    intro S hS hS1
    rw [← hIccm]
    apply setIntegral_mono_set (hAi.mono_set (Icc_subset_Icc le_rfl hm.2))
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall (fun t ht => hApos t ⟨ht.1, ht.2.trans hm.2⟩)
    · apply Filter.Eventually.of_forall
      intro t ht
      change t ∈ S \ Ioi m at ht
      change t ∈ Icc 0 m
      exact ⟨(hS1 ht.1).1, not_lt.1 ht.2⟩
  -- values of the bins
  have hpv1 : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc (0 : ℝ) 1 →
      pieceValue v1 S = pieceValue vA S / 2 + 1 * ∫ x in S ∩ Ioi m, vA x :=
    fun S hS hS1 => pv_step vA m hAi 2 1 S hS hS1
  have hpv2 : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc (0 : ℝ) 1 →
      pieceValue v2 S = pieceValue vA S / 4 + 3 / 2 * ∫ x in S ∩ Ioi m, vA x :=
    fun S hS hS1 => pv_step vA m hAi 4 (3 / 2) S hS hS1
  -- integrability and totals
  have hv1i : IntegrableOn v1 (Icc (0 : ℝ) 1) :=
    (hAi.div_const 2).add ((hAi.indicator measurableSet_Ioi).const_mul 1)
  have hv2i : IntegrableOn v2 (Icc (0 : ℝ) 1) :=
    (hAi.div_const 4).add ((hAi.indicator measurableSet_Ioi).const_mul (3 / 2))
  have hrIcc : ∫ x in Icc (0 : ℝ) 1 ∩ Ioi m, vA x = 1 / 2 := by
    have h := pv_split vA m hAi (Icc (0 : ℝ) 1) subset_rfl
    have e : Icc (0 : ℝ) 1 \ Ioi m = Icc 0 m := by
      ext t; simp only [mem_sdiff, mem_Icc, mem_Ioi, not_lt]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hm.2⟩, h3⟩
    unfold pieceValue at h
    rw [e, hAt, hIccm] at h
    linarith
  have hv1t : ∫ t in Icc (0 : ℝ) 1, v1 t = 1 := by
    have := hpv1 (Icc 0 1) measurableSet_Icc subset_rfl
    unfold pieceValue at this; rw [this, hAt, hrIcc]; norm_num
  have hv2t : ∫ t in Icc (0 : ℝ) 1, v2 t = 1 := by
    have := hpv2 (Icc 0 1) measurableSet_Icc subset_rfl
    unfold pieceValue at this; rw [this, hAt, hrIcc]; norm_num
  have hv1D : IsDensity (δ / 4) (7 * Δ / 4) v1 := by
    refine ⟨hv1i, fun t ht => ?_, hv1t⟩
    have := hind t ht; have := hAb t ht
    simp only [hv1]; constructor <;> nlinarith
  have hv2D : IsDensity (δ / 4) (7 * Δ / 4) v2 := by
    refine ⟨hv2i, fun t ht => ?_, hv2t⟩
    have := hind t ht; have := hAb t ht
    simp only [hv2]; constructor <;> nlinarith
  -- values of an initial segment `[0, p]` with `m ≤ p`
  have hseg : ∀ p ∈ Icc (0 : ℝ) 1, m ≤ p →
      ∫ x in Ioc (0 : ℝ) p ∩ Ioi m, vA x = (∫ t in (0 : ℝ)..p, vA t) - 1 / 2 := by
    intro p hp hmp
    have e : Ioc (0 : ℝ) p ∩ Ioi m = Ioc m p := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_lt hm.1 h1, h2⟩, h1⟩
    rw [e, ← intervalIntegral.integral_of_le hmp, ← hFm]
    rw [intervalIntegral.integral_interval_sub_left (ii_of_on vA hAi 0 p ⟨le_rfl, zero_le_one⟩ hp)
      (ii_of_on vA hAi 0 m ⟨le_rfl, zero_le_one⟩ hm)]
  have hseg_v : ∀ (a b : ℝ) (p : ℝ), p ∈ Icc (0 : ℝ) 1 → m ≤ p →
      ∫ t in (0 : ℝ)..p, (vA t / a + b * (Ioi m).indicator vA t) =
        (∫ t in (0 : ℝ)..p, vA t) / a + b * ((∫ t in (0 : ℝ)..p, vA t) - 1 / 2) := by
    intro a b p hp hmp
    have hsub : Ioc (0 : ℝ) p ⊆ Icc 0 1 := fun t ht => ⟨ht.1.le, ht.2.trans hp.2⟩
    have := pv_step vA m hAi a b (Ioc 0 p) measurableSet_Ioc hsub
    unfold pieceValue at this
    rw [intervalIntegral.integral_of_le hp.1, intervalIntegral.integral_of_le hp.1, this,
      hseg p hp hmp, intervalIntegral.integral_of_le hp.1]
  -- Stackelberg values
  have hstack1 : 2 / 3 ≤ stackValue (kCutGame k) vA v1 := by
    have h := stack_lower_oneCut k hk1 vA v1 hApos hAi hAt hv1i hv1t p1 hp1 (by
      rw [show (fun t => v1 t) = fun t => vA t / 2 + 1 * (Ioi m).indicator vA t from rfl,
        hseg_v 2 1 p1 hp1 hmp1, hFp1]; norm_num)
    rwa [hFp1] at h
  have hstack2 : 5 / 7 ≤ stackValue (kCutGame k) vA v2 := by
    have h := stack_lower_oneCut k hk1 vA v2 hApos hAi hAt hv2i hv2t p2 hp2 (by
      rw [show (fun t => v2 t) = fun t => vA t / 4 + 3 / 2 * (Ioi m).indicator vA t from rfl,
        hseg_v 4 (3 / 2) p2 hp2 hmp2, hFp2]; norm_num)
    rwa [hFp2] at h
  -- per-round analysis
  have hround : ∀ (x : CutVec k) (b : Fin 2),
      pieceValue v1 (altPiece x.1 b.rev) ≤ pieceValue v1 (altPiece x.1 b) →
      pieceValue vA (altPiece x.1 b.rev) ≤ 2 / 3 ∧
      max (pieceValue v2 (altPiece x.1 0)) (pieceValue v2 (altPiece x.1 1)) -
        pieceValue v2 (altPiece x.1 b) ≤ 6 * (2 / 3 - pieceValue vA (altPiece x.1 b.rev)) := by
    intro x b hb
    have mb := altPiece_measurable x b
    have mr := altPiece_measurable x b.rev
    have sb := altPiece_subset x b
    have sr := altPiece_subset x b.rev
    have eA := pv_add_rev' x b vA hAi
    have e1 := pv_add_rev' x b v1 hv1i
    have e2 := pv_add_rev' x b v2 hv2i
    rw [hAt] at eA; rw [hv1t] at e1; rw [hv2t] at e2
    have p1b := hpv1 _ mb sb
    have p1r := hpv1 _ mr sr
    have p2b := hpv2 _ mb sb
    have p2r := hpv2 _ mr sr
    have rb := hr_nonneg _ mb sb
    have rr := hr_nonneg _ mr sr
    have lr := hl_le _ mr sr
    have splr := pv_split vA m hAi _ sr
    have hAb0 := pv_nonneg_of x b vA hApos
    have hAr0 := pv_nonneg_of x b.rev vA hApos
    have h2b0 : 0 ≤ pieceValue v2 (altPiece x.1 b) := by rw [p2b]; positivity
    have h2r0 : 0 ≤ pieceValue v2 (altPiece x.1 b.rev) := by rw [p2r]; positivity
    have hU : pieceValue vA (altPiece x.1 b.rev) ≤ 2 / 3 := by linarith
    refine ⟨hU, ?_⟩
    have hmax : max (pieceValue v2 (altPiece x.1 0)) (pieceValue v2 (altPiece x.1 1)) =
        max (pieceValue v2 (altPiece x.1 b)) (pieceValue v2 (altPiece x.1 b.rev)) := by
      fin_cases b
      · rfl
      · exact max_comm _ _
    rw [hmax]
    by_cases hcase : pieceValue v2 (altPiece x.1 b.rev) ≤ pieceValue v2 (altPiece x.1 b)
    · rw [max_eq_left hcase]; linarith
    · push Not at hcase
      rw [max_eq_right hcase.le]
      -- a distinguishing round: Alice's piece is worth less than 1/2 to her
      have : pieceValue vA (altPiece x.1 b.rev) < 1 / 2 := by linarith
      linarith
  -- apply the hypothesis with a myopic Bob for `v1`
  obtain ⟨C, T₀, hC⟩ := hSA 0 (by norm_num) 1 one_pos
  refine ⟨v2, hv2D, 6 * C, 1 / 21, by norm_num, T₀, fun T hT => ⟨myopicBob k v1, ?_, ?_⟩⟩
  · -- Bob's regret
    have hmy := myopicBob_isMyopic k v1
    have hB1 : regB (kCutGame k) v1 SA (myopicBob k v1) T ≤ 1 * (T : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one]
      have : regB (kCutGame k) v1 SA (myopicBob k v1) T = 0 := by
        unfold regB
        apply Finset.sum_eq_zero
        intro t _
        unfold bobUtil bobBin
        set x := aliceAct (kCutGame k) SA (myopicBob k v1) T t
        set b := myopicBob k v1 T (history (kCutGame k) SA (myopicBob k v1) T t) x
        have hb := hmy T (history (kCutGame k) SA (myopicBob k v1) T t) x
        change pieceValue v1 (altPiece x.1 b.rev) ≤ pieceValue v1 (altPiece x.1 b) at hb
        change max (pieceValue v1 (altPiece x.1 0)) (pieceValue v1 (altPiece x.1 1)) -
          pieceValue v1 (altPiece x.1 b) = 0
        rw [max_fin2 (fun j => pieceValue v1 (altPiece x.1 j)) b]
        beta_reduce
        rw [max_eq_left hb]; ring
      rw [this]; norm_num
    have hA1 := hC T hT v1 hv1D (myopicBob k v1) hB1
    suffices hcmp : regB (kCutGame k) v2 SA (myopicBob k v1) T ≤
        6 * regA (kCutGame k) vA v1 SA (myopicBob k v1) T by nlinarith
    unfold regB regA
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    unfold bobUtil aliceUtil bobBin
    set x := aliceAct (kCutGame k) SA (myopicBob k v1) T t
    set b := myopicBob k v1 T (history (kCutGame k) SA (myopicBob k v1) T t) x
    have hb := hmy T (history (kCutGame k) SA (myopicBob k v1) T t) x
    change pieceValue v1 (altPiece x.1 b.rev) ≤ pieceValue v1 (altPiece x.1 b) at hb
    change max (pieceValue v2 (altPiece x.1 0)) (pieceValue v2 (altPiece x.1 1)) -
      pieceValue v2 (altPiece x.1 b) ≤
      6 * (stackValue (kCutGame k) vA v1 - pieceValue vA (altPiece x.1 b.rev))
    have := (hround x b hb).2
    linarith
  · -- Alice's regret
    have hmy := myopicBob_isMyopic k v1
    unfold regA
    have : (1 / 21 : ℝ) * (T : ℝ) = ∑ t ∈ Finset.range T, (1 / 21 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [this]
    apply Finset.sum_le_sum
    intro t _
    unfold aliceUtil bobBin
    set x := aliceAct (kCutGame k) SA (myopicBob k v1) T t
    set b := myopicBob k v1 T (history (kCutGame k) SA (myopicBob k v1) T t) x
    have hb := hmy T (history (kCutGame k) SA (myopicBob k v1) T t) x
    change pieceValue v1 (altPiece x.1 b.rev) ≤ pieceValue v1 (altPiece x.1 b) at hb
    change 1 / 21 ≤ stackValue (kCutGame k) vA v2 - pieceValue vA (altPiece x.1 b.rev)
    have := (hround x b hb).1
    linarith

end DuelingMultiPieces

open DuelingMultiPieces MeasureTheory Set in
theorem solution (k : ℕ) (hk : 2 ≤ k) (β : ℝ) (hβ : β < 1) (δ Δ : ℝ) (hδ : 0 < δ)
    (hδΔ : δ ≤ Δ) (vA : ℝ → ℝ) (hvA : IsDensity δ Δ vA) (SA : AliceStrategy (kCutGame k))
    (hSA : ∀ α : ℝ, α < 1 → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB → ∀ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ c * (T : ℝ) ^ α →
          regA (kCutGame k) vA vB SA SB T ≤ C * (T : ℝ) ^ β) :
    ∃ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB ∧ ∃ C' : ℝ, ∃ c'' : ℝ, 0 < c'' ∧ ∃ T₁ : ℕ,
      ∀ T : ℕ, T₁ ≤ T → ∃ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ β ∧
          c'' * (T : ℝ) ≤ regA (kCutGame k) vA vB SA SB T :=
  proposition_9' k hk β hβ δ Δ hδ hδΔ vA hvA SA hSA
