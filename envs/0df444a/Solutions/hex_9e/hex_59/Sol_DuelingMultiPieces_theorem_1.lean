-- Prove2me | solution 1 for DuelingMultiPieces.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:45:23.178083+00:00
-- url     : https://prove2.me/submissions/1d06f748-c502-4632-b38c-6565119ea8af

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame
import Theorems.hex_20.hex_a7.Thm_DuelingMultiPieces_lemma_3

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

/-! ### Densities: interval values -/

/-- `V(a,b) = ∫_a^b v`. -/
noncomputable def ival (v : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, v t

section Dens

variable {δ Δ : ℝ} {v : ℝ → ℝ}

lemma dens_ii (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable v volume a b := by
  apply (hv.1.mono_set _).intervalIntegrable
  exact uIcc_subset_Icc ha hb

lemma ival_add (hv : IsDensity δ Δ v) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) : ival v a b + ival v b c = ival v a c :=
  intervalIntegral.integral_add_adjacent_intervals (dens_ii hv ha hb) (dens_ii hv hb hc)

lemma ival_lower (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : δ * (b - a) ≤ ival v a b := by
  unfold ival
  have : ∫ t in a..b, δ = δ * (b - a) := by simp [mul_comm]
  rw [← this]
  apply intervalIntegral.integral_mono_on hab (by simp) (dens_ii hv ha hb)
  intro t ht
  exact (hv.2.1 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).1

lemma ival_upper (hv : IsDensity δ Δ v) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : ival v a b ≤ Δ * (b - a) := by
  unfold ival
  have : ∫ t in a..b, Δ = Δ * (b - a) := by simp [mul_comm]
  rw [← this]
  apply intervalIntegral.integral_mono_on hab (dens_ii hv ha hb) (by simp)
  intro t ht
  exact (hv.2.1 t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).2

lemma ival_total (hv : IsDensity δ Δ v) : ival v 0 1 = 1 := by
  unfold ival
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hv.2.2

lemma ival_self (a : ℝ) : ival v a a = 0 := by simp [ival]

lemma dens_delta_le_one (hv : IsDensity δ Δ v) : δ ≤ 1 := by
  have := ival_lower hv (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [ival_total hv] at this; linarith

lemma dens_one_le_Delta (hv : IsDensity δ Δ v) : 1 ≤ Δ := by
  have := ival_upper hv (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [ival_total hv] at this; linarith

lemma ival_nonneg (hv : IsDensity δ Δ v) (hδ : 0 < δ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : 0 ≤ ival v a b := by
  have := ival_lower hv ha hb hab; nlinarith

/-- Strict monotonicity in the right endpoint, quantitative form. -/
lemma ival_mono_right (hv : IsDensity δ Δ v) {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hbc : b ≤ c) :
    ival v a b + δ * (c - b) ≤ ival v a c := by
  rw [← ival_add hv ha hb hc]
  have := ival_lower hv hb hc hbc
  linarith

end Dens

/-! ### Two-cut partitions -/

/-- The 2-cut vector `(a, b)`, clamped into `0 ≤ a ≤ b ≤ 1`. -/
noncomputable def mk2 (a b : ℝ) : CutVec 2 :=
  ⟨![max 0 (min a 1), max (max 0 (min a 1)) (min b 1)], by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp⟩

lemma mk2_cutPt (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    cutPt (mk2 a b).1 0 = 0 ∧ cutPt (mk2 a b).1 1 = a ∧ cutPt (mk2 a b).1 2 = b ∧
      cutPt (mk2 a b).1 3 = 1 := by
  refine ⟨cutPt_zero _, ?_, ?_, cutPt_of_gt _ (by norm_num)⟩
  · simp [cutPt, mk2, min_eq_left (hab.trans hb), max_eq_right ha]
  · simp [cutPt, mk2, min_eq_left (hab.trans hb), max_eq_right ha, min_eq_left hb,
      max_eq_right hab]

/-- Values of the two bins of `mk2 a b`. -/
lemma pv_mk2 {δ Δ : ℝ} {v : ℝ → ℝ} (hv : IsDensity δ Δ v) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    pieceValue v (altPiece (mk2 a b).1 1) = ival v a b ∧
      pieceValue v (altPiece (mk2 a b).1 0) = 1 - ival v a b := by
  obtain ⟨h0, h1, h2, h3⟩ := mk2_cutPt a b ha hab hb
  have hs := pieceValue_add (mk2 a b) v hv.1
  rw [hv.2.2] at hs
  have hb1 : pieceValue v (altPiece (mk2 a b).1 1) = ival v a b := by
    unfold pieceValue
    rw [integral_altPiece (mk2 a b) 1 v hv.1]
    have : (Finset.range (2 + 1)).filter (fun i => i % 2 = ((1 : Fin 2) : ℕ)) = {1} := by decide
    rw [this, Finset.sum_singleton, h1, h2]; rfl
  refine ⟨hb1, ?_⟩
  linarith

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

section Trans

lemma stack_set_nonempty' (k : ℕ) (vA vB : ℝ → ℝ) :
    {u : ℝ | ∃ (a : (kCutGame k).Act) (j : Fin 2),
      pieceValue vB ((kCutGame k).pieces a j) ≤ pieceValue vB ((kCutGame k).pieces a j.rev) ∧
        u = pieceValue vA ((kCutGame k).pieces a j)}.Nonempty := by
  let a : (kCutGame k).Act := ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  by_cases h : pieceValue vB ((kCutGame k).pieces a 0) ≤ pieceValue vB ((kCutGame k).pieces a 1)
  · exact ⟨_, a, 0, h, rfl⟩
  · exact ⟨_, a, 1, (lt_of_not_ge h).le, rfl⟩

lemma le_stackValue' {k : ℕ} (vA vB : ℝ → ℝ) (hvA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ vA t)
    (hvAi : IntegrableOn vA (Icc (0 : ℝ) 1)) (htot : ∫ t in Icc (0 : ℝ) 1, vA t = 1)
    (x : CutVec k) (j : Fin 2)
    (hx : pieceValue vB (altPiece x.1 j) ≤ pieceValue vB (altPiece x.1 j.rev)) :
    pieceValue vA (altPiece x.1 j) ≤ stackValue (kCutGame k) vA vB := by
  unfold stackValue
  refine le_csSup ⟨1, ?_⟩ ⟨x, j, hx, rfl⟩
  rintro u ⟨a, j', _, rfl⟩
  have h := pieceValue_add a vA hvAi
  rw [htot] at h
  have h0 : 0 ≤ pieceValue vA (altPiece a.1 0) := by
    unfold pieceValue
    exact setIntegral_nonneg (altPiece_measurable a 0) (fun t ht => hvA t (altPiece_subset a 0 ht))
  have h1 : 0 ≤ pieceValue vA (altPiece a.1 1) := by
    unfold pieceValue
    exact setIntegral_nonneg (altPiece_measurable a 1) (fun t ht => hvA t (altPiece_subset a 1 ht))
  change pieceValue vA (altPiece a.1 j') ≤ 1
  fin_cases j' <;> simp <;> linarith

variable {δ Δ : ℝ} {vA : ℝ → ℝ}

/-- Alice's density, extended by `0` outside `[0,1]`. -/
noncomputable def vext (vA : ℝ → ℝ) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator vA

/-- Alice's cumulative value `Φ(t) = ∫_0^t v_A`. -/
noncomputable def Phi (vA : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, vext vA s

lemma vext_integrable (hv : IsDensity δ Δ vA) : Integrable (vext vA) := by
  unfold vext
  exact (integrable_indicator_iff measurableSet_Icc).2 hv.1

lemma vext_nonneg (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (t : ℝ) : 0 ≤ vext vA t := by
  unfold vext indicator
  split_ifs with h
  · exact hδ.le.trans (hv.2.1 t h).1
  · rfl

lemma Phi_continuous (hv : IsDensity δ Δ vA) : Continuous (Phi vA) := by
  unfold Phi
  exact intervalIntegral.continuous_primitive
    (fun a b => (vext_integrable hv).intervalIntegrable) 0

lemma Phi_eq (hv : IsDensity δ Δ vA) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Phi vA t = ival vA 0 t := by
  unfold Phi ival
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  unfold vext
  rw [indicator_of_mem (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1, hs.2.trans ht.2⟩)]

lemma Phi_sub (hv : IsDensity δ Δ vA) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : Phi vA b - Phi vA a = ival vA a b := by
  rw [Phi_eq hv ha, Phi_eq hv hb, ← ival_add hv ⟨le_rfl, zero_le_one⟩ ha hb]; ring

lemma Phi_zero : Phi vA 0 = 0 := by simp [Phi]

lemma Phi_one (hv : IsDensity δ Δ vA) : Phi vA 1 = 1 := by
  rw [Phi_eq hv ⟨zero_le_one, le_rfl⟩, ival_total hv]

lemma Phi_mono (hv : IsDensity δ Δ vA) (hδ : 0 < δ) : Monotone (Phi vA) := by
  intro a b hab
  unfold Phi
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((vext_integrable hv).intervalIntegrable (a := 0) (b := a))
    ((vext_integrable hv).intervalIntegrable (a := a) (b := b))]
  have : 0 ≤ ∫ s in a..b, vext vA s :=
    intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => vext_nonneg hv hδ t)
  linarith

lemma Phi_strict (hv : IsDensity δ Δ vA) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : Phi vA a + δ * (b - a) ≤ Phi vA b := by
  have := Phi_sub hv ha hb
  have := ival_lower hv ha hb hab
  linarith

lemma Phi_mem (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Phi vA t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← Phi_zero (vA := vA)]; exact Phi_mono hv hδ ht.1
  · rw [← Phi_one hv]; exact Phi_mono hv hδ ht.2

/-- The pushforward of `v_A · dx` on `[a,b]` under `Φ` is Lebesgue measure on `[Φ a, Φ b]`. -/
lemma map_Phi (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ((volume.restrict (Icc a b)).withDensity (fun s => ENNReal.ofReal (vext vA s))).map (Phi vA) =
      volume.restrict (Icc (Phi vA a) (Phi vA b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (Phi vA a) (Phi vA b))) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  symm
  apply Measure.ext_of_Iic
  intro y
  have hPm : Measurable (Phi vA) := (Phi_continuous hv).measurable
  rw [Measure.map_apply hPm measurableSet_Iic, withDensity_apply _ (hPm measurableSet_Iic),
    Measure.restrict_restrict (hPm measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  have hcont := Phi_continuous (vA := vA) hv
  -- the integral of `v_A` over a subinterval
  have hint : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      ∫⁻ s in Icc c d, ENNReal.ofReal (vext vA s) = ENNReal.ofReal (Phi vA d - Phi vA c) := by
    intro c d hc hcd hd
    rw [← ofReal_integral_eq_lintegral_ofReal ((vext_integrable hv).integrableOn)
      (Filter.Eventually.of_forall (fun t => vext_nonneg hv hδ t))]
    congr 1
    unfold Phi
    rw [intervalIntegral.integral_interval_sub_left
      ((vext_integrable hv).intervalIntegrable) ((vext_integrable hv).intervalIntegrable),
      intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  rcases lt_or_ge y (Phi vA a) with hy | hy
  · -- nothing below `y`
    have h1 : Iic y ∩ Icc (Phi vA a) (Phi vA b) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false, iff_false]
      intro ⟨h2, ⟨h1, _⟩⟩; linarith
    have h2 : Phi vA ⁻¹' Iic y ∩ Icc a b = ∅ := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_empty_iff_false,
        iff_false]
      intro ⟨h1, h2, _⟩
      have := Phi_mono hv hδ h2; linarith
    rw [h1, h2]; simp
  rcases le_or_gt (Phi vA b) y with hy' | hy'
  · -- everything below `y`
    have h1 : Iic y ∩ Icc (Phi vA a) (Phi vA b) = Icc (Phi vA a) (Phi vA b) := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.2.trans hy', h⟩
    have h2 : Phi vA ⁻¹' Iic y ∩ Icc a b = Icc a b := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨(Phi_mono hv hδ h.2).trans hy', h⟩
    rw [h1, h2, hint a b le_rfl hab le_rfl, Real.volume_Icc]
  · -- `y = Φ t` for some `t ∈ [a, b]`
    obtain ⟨t, ⟨hat, htb⟩, hty⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hy, hy'.le⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hat, htb.trans hb.2⟩
    have h1 : Iic y ∩ Icc (Phi vA a) (Phi vA b) = Icc (Phi vA a) y := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, ⟨h.1, h.2.trans hy'.le⟩⟩
    have h2 : Phi vA ⁻¹' Iic y ∩ Icc a b = Icc a t := by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h2, ?_⟩
        by_contra hc
        push Not at hc
        have := Phi_strict hv htI ⟨ha.1.trans h2, h3.trans hb.2⟩ hc.le
        have : 0 < δ * (s - t) := mul_pos hδ (by linarith)
        linarith
      · rintro ⟨h1, h2⟩
        exact ⟨hty ▸ Phi_mono hv hδ h2, h1, h2.trans htb⟩
    rw [h1, h2, hint a t le_rfl hat htb, Real.volume_Icc, hty]

/-- **Change of variables along `Φ`.** -/
lemma transport_integral (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (g : ℝ → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ u, |g u| ≤ M) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    ∫ s in a..b, g (Phi vA s) * vA s = ∫ u in Phi vA a..Phi vA b, g u := by
  have hPm : Measurable (Phi vA) := (Phi_continuous hv).measurable
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (Phi_mono hv hδ hab),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← map_Phi hv hδ ha hb hab, integral_map hPm.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (vext_nonneg hv hδ s)]
    unfold vext; rw [indicator_of_mem hsI]; ring
  · exact ((vext_integrable hv).aestronglyMeasurable.aemeasurable.ennreal_ofReal).restrict
  · exact Filter.Eventually.of_forall (fun s => ENNReal.ofReal_lt_top)

/-! ### Transporting cut vectors -/

/-- Transported Bob density `v_B = (σ ∘ Φ) · v_A`. -/
noncomputable def tdens (vA σ : ℝ → ℝ) (s : ℝ) : ℝ := σ (Phi vA s) * vA s

/-- The transported cut vector `Φ ∘ x`. -/
noncomputable def tcut (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (x : CutVec k) : CutVec k :=
  ⟨fun i => Phi vA (x.1 i), fun _ _ h => Phi_mono hv hδ (x.2.1 h), fun i => Phi_mem hv hδ (x.2.2 i)⟩

lemma cutPt_tcut (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (x : CutVec k) (i : ℕ) :
    cutPt (tcut hv hδ x).1 i = Phi vA (cutPt x.1 i) := by
  unfold cutPt
  split_ifs with h0 h1
  · exact Phi_zero.symm
  · rfl
  · exact (Phi_one hv).symm

lemma tdens_integrableOn (hv : IsDensity δ Δ vA) (σ : ℝ → ℝ) (hσ : Measurable σ) (M : ℝ)
    (hM : ∀ u, |σ u| ≤ M) : IntegrableOn (tdens vA σ) (Icc (0 : ℝ) 1) := by
  unfold tdens
  refine Integrable.bdd_mul (c := M) hv.1 ?_ (Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs]; exact hM _))
  exact (hσ.comp (Phi_continuous hv).measurable).aestronglyMeasurable

lemma pv_tdens (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (σ : ℝ → ℝ) (hσ : Measurable σ) (M : ℝ)
    (hM : ∀ u, |σ u| ≤ M) {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue (tdens vA σ) (altPiece x.1 j) = pieceValue σ (altPiece (tcut hv hδ x).1 j) := by
  have hσi : IntegrableOn σ (Icc (0 : ℝ) 1) :=
    Measure.integrableOn_of_bounded (M := M) (by simp) hσ.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by rw [Real.norm_eq_abs]; exact hM u))
  unfold pieceValue
  rw [integral_altPiece x j _ (tdens_integrableOn hv σ hσ M hM),
    integral_altPiece (tcut hv hδ x) j _ hσi]
  apply Finset.sum_congr rfl
  intro i _
  rw [cutPt_tcut, cutPt_tcut]
  exact transport_integral hv hδ σ hσ M hM (cutPt_mem x i) (cutPt_mem x (i + 1)) (cutPt_succ_le x i)

lemma pv_alice (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (x : CutVec k) (j : Fin 2) :
    pieceValue vA (altPiece x.1 j) = pieceValue (fun _ => 1) (altPiece (tcut hv hδ x).1 j) := by
  have := pv_tdens hv hδ (fun _ => 1) measurable_const 1 (fun _ => by simp) x j
  rw [← this]
  unfold tdens pieceValue
  simp

/-- Every cut vector is a transported one. -/
lemma tcut_surj (hv : IsDensity δ Δ vA) (hδ : 0 < δ) {k : ℕ} (y : CutVec k) :
    ∃ x : CutVec k, tcut hv hδ x = y := by
  have hex : ∀ i : Fin k, ∃ p ∈ Icc (0 : ℝ) 1, Phi vA p = y.1 i := by
    intro i
    obtain ⟨p, hp, hpy⟩ := intermediate_value_Icc zero_le_one (Phi_continuous hv).continuousOn
      (show y.1 i ∈ Icc (Phi vA 0) (Phi vA 1) by rw [Phi_zero, Phi_one hv]; exact y.2.2 i)
    exact ⟨p, hp, hpy⟩
  choose p hp hpy using hex
  refine ⟨⟨p, fun i i' hii' => ?_, hp⟩, ?_⟩
  · by_contra hc
    push Not at hc
    have := Phi_strict hv (hp i') (hp i) hc.le
    have : 0 < δ * (p i - p i') := mul_pos hδ (by linarith)
    have := y.2.1 hii'
    rw [← hpy i, ← hpy i'] at this
    linarith
  · apply Subtype.ext
    funext i
    exact hpy i

lemma tdens_isDensity (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (σ : ℝ → ℝ) (hσ : Measurable σ)
    (M : ℝ) (hM : ∀ u, |σ u| ≤ M) (m m' : ℝ) (hm : 0 ≤ m)
    (hσb : ∀ u ∈ Icc (0 : ℝ) 1, m ≤ σ u ∧ σ u ≤ m') (htot : ∫ u in (0 : ℝ)..1, σ u = 1) :
    IsDensity (δ * m) (Δ * m') (tdens vA σ) := by
  refine ⟨tdens_integrableOn hv σ hσ M hM, fun s hs => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hσb _ (Phi_mem hv hδ hs)
    obtain ⟨h3, h4⟩ := hv.2.1 s hs
    unfold tdens
    have hm' : 0 ≤ m' := hm.trans (h1.trans h2)
    constructor
    · rw [mul_comm δ m]; exact mul_le_mul h1 h3 hδ.le (hm.trans h1)
    · rw [mul_comm Δ m']; exact mul_le_mul h2 h4 (hδ.le.trans h3) hm'
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have := transport_integral hv hδ σ hσ M hM ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one
    rw [Phi_zero, Phi_one hv] at this
    unfold tdens
    rw [this, htot]

lemma stack_tdens_ge (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (σ : ℝ → ℝ) (hσ : Measurable σ)
    (M : ℝ) (hM : ∀ u, |σ u| ≤ M) (k : ℕ) :
    stackValue (kCutGame k) (fun _ => 1) σ ≤ stackValue (kCutGame k) vA (tdens vA σ) := by
  apply csSup_le (stack_set_nonempty' k _ _)
  rintro u ⟨y, j, hj, rfl⟩
  obtain ⟨x, rfl⟩ := tcut_surj hv hδ y
  have hfeas : pieceValue (tdens vA σ) (altPiece x.1 j) ≤ pieceValue (tdens vA σ) (altPiece x.1 j.rev) := by
    rw [pv_tdens hv hδ σ hσ M hM, pv_tdens hv hδ σ hσ M hM]; exact hj
  have := le_stackValue' vA (tdens vA σ) (fun t ht => hδ.le.trans (hv.2.1 t ht).1) hv.1 hv.2.2 x j hfeas
  rw [pv_alice hv hδ] at this
  exact this

end Trans

end Aux

end DuelingMultiPieces

namespace DuelingMultiPieces

open MeasureTheory Set

namespace Aux

/-! ### The log-scale partition of `(0, 1/2)` -/

/-- `G j = 1 / (log (j+1) + 2)`, so `G 0 = 1/2`, decreasing to `0`. -/
noncomputable def G (j : ℕ) : ℝ := 1 / (Real.log ((j : ℝ) + 1) + 2)

lemma log_succ_nonneg (j : ℕ) : 0 ≤ Real.log ((j : ℝ) + 1) :=
  Real.log_nonneg (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)

lemma G_pos (j : ℕ) : 0 < G j := by
  unfold G; have := log_succ_nonneg j; positivity

lemma G_zero : G 0 = 1 / 2 := by simp [G]

lemma G_le_half (j : ℕ) : G j ≤ 1 / 2 := by
  unfold G
  have := log_succ_nonneg j
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma G_succ_lt (j : ℕ) : G (j + 1) < G j := by
  unfold G
  have h1 := log_succ_nonneg j
  have h2 : Real.log ((j : ℝ) + 1) < Real.log (((j + 1 : ℕ) : ℝ) + 1) := by
    apply Real.log_lt_log (by positivity); push_cast; linarith
  have h3 : 0 ≤ Real.log (((j + 1 : ℕ) : ℝ) + 1) := log_succ_nonneg (j + 1)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

lemma G_anti : StrictAnti G := strictAnti_nat_of_succ_lt G_succ_lt

lemma exists_G_lt (u : ℝ) (hu : 0 < u) : ∃ j, G j < u := by
  -- `G j < u` once `log (j+1) > 1/u`
  obtain ⟨j, hj⟩ := exists_nat_gt (Real.exp (1 / u))
  refine ⟨j, ?_⟩
  unfold G
  have hl : 1 / u < Real.log ((j : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  have h1 : 0 < 1 / u := by positivity
  rw [div_lt_iff₀ (by linarith)]
  have : 1 < u * Real.log ((j : ℝ) + 1) := by
    rw [div_lt_iff₀ hu] at hl; linarith
  nlinarith

/-- Midpoint of the `j`-th interval. -/
noncomputable def Gm (j : ℕ) : ℝ := (G (j + 1) + G j) / 2

/-- Left and right halves of `[G (j+1), G j)`. -/
noncomputable def Lh (j : ℕ) : Set ℝ := Ico (G (j + 1)) (Gm j)
noncomputable def Rh (j : ℕ) : Set ℝ := Ico (Gm j) (G j)

/-- Bob's heavy half of interval `j` under the bit `b`: `L` if `b`, else `R`. -/
noncomputable def heavy (b : Bool) (j : ℕ) : Set ℝ := if b then Lh j else Rh j
/-- Alice's preferred (light) half. -/
noncomputable def light (b : Bool) (j : ℕ) : Set ℝ := if b then Rh j else Lh j

/-- The heavy set `H_s`. -/
noncomputable def Hs (s : ℕ → Bool) : Set ℝ := ⋃ j, heavy (s j) j

lemma measurableSet_heavy (b : Bool) (j : ℕ) : MeasurableSet (heavy b j) := by
  unfold heavy; split_ifs <;> exact measurableSet_Ico
lemma measurableSet_light (b : Bool) (j : ℕ) : MeasurableSet (light b j) := by
  unfold light; split_ifs <;> exact measurableSet_Ico
lemma measurableSet_Hs (s : ℕ → Bool) : MeasurableSet (Hs s) :=
  MeasurableSet.iUnion (fun j => measurableSet_heavy _ j)

/-- Half-length of interval `j`. -/
noncomputable def dh (j : ℕ) : ℝ := (G j - G (j + 1)) / 2

lemma dh_pos (j : ℕ) : 0 < dh j := by unfold dh; linarith [G_succ_lt j]

lemma vol_Lh (j : ℕ) : volume (Lh j) = ENNReal.ofReal (dh j) := by
  unfold Lh Gm dh; rw [Real.volume_Ico]; congr 1; ring
lemma vol_Rh (j : ℕ) : volume (Rh j) = ENNReal.ofReal (dh j) := by
  unfold Rh Gm dh; rw [Real.volume_Ico]; congr 1; ring
lemma vol_heavy (b : Bool) (j : ℕ) : volume (heavy b j) = ENNReal.ofReal (dh j) := by
  unfold heavy; split_ifs; exacts [vol_Lh j, vol_Rh j]
lemma vol_light (b : Bool) (j : ℕ) : volume (light b j) = ENNReal.ofReal (dh j) := by
  unfold light; split_ifs; exacts [vol_Rh j, vol_Lh j]

lemma Lh_sub (j : ℕ) : Lh j ⊆ Ico (G (j + 1)) (G j) := by
  unfold Lh Gm; intro x hx; have := G_succ_lt j; exact ⟨hx.1, by linarith [hx.2]⟩
lemma Rh_sub (j : ℕ) : Rh j ⊆ Ico (G (j + 1)) (G j) := by
  unfold Rh Gm; intro x hx; have := G_succ_lt j; exact ⟨by linarith [hx.1], hx.2⟩
lemma heavy_sub (b : Bool) (j : ℕ) : heavy b j ⊆ Ico (G (j + 1)) (G j) := by
  unfold heavy; split_ifs; exacts [Lh_sub j, Rh_sub j]
lemma light_sub (b : Bool) (j : ℕ) : light b j ⊆ Ico (G (j + 1)) (G j) := by
  unfold light; split_ifs; exacts [Rh_sub j, Lh_sub j]

lemma Lh_Rh_disj (j : ℕ) : Disjoint (Lh j) (Rh j) := by
  rw [Set.disjoint_left]; intro x h1 h2; unfold Lh at h1; unfold Rh at h2; linarith [h1.2, h2.1]

lemma heavy_light_disj (b : Bool) (j : ℕ) : Disjoint (heavy b j) (light b j) := by
  unfold heavy light; split_ifs
  · exact Lh_Rh_disj j
  · exact (Lh_Rh_disj j).symm

lemma Ico_disj {i j : ℕ} (h : i ≠ j) :
    Disjoint (Ico (G (i + 1)) (G i)) (Ico (G (j + 1)) (G j)) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne h with h | h
  · have : G j ≤ G (i + 1) := G_anti.antitone (by omega)
    linarith [hi.1, hj.2]
  · have : G i ≤ G (j + 1) := G_anti.antitone (by omega)
    linarith [hj.1, hi.2]

lemma iUnion_Ico : (⋃ j, Ico (G (j + 1)) (G j)) = Ioo (0 : ℝ) (1 / 2) := by
  ext u
  simp only [mem_iUnion, mem_Ico, mem_Ioo]
  constructor
  · rintro ⟨j, h1, h2⟩
    exact ⟨lt_of_lt_of_le (G_pos _) h1, lt_of_lt_of_le h2 (G_le_half j)⟩
  · rintro ⟨h0, h1⟩
    classical
    have hex : ∃ j, G (j + 1) ≤ u := by
      obtain ⟨j, hj⟩ := exists_G_lt u h0
      exact ⟨j, (G_anti.antitone (Nat.le_succ j)).trans hj.le⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, G_zero]; exact h1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this

/-- The heavy set has Lebesgue measure `1/4`. -/
lemma vol_Hs (s : ℕ → Bool) : volume (Hs s) = ENNReal.ofReal (1 / 4) := by
  have hdisjH : Pairwise (Function.onFun Disjoint (fun j => heavy (s j) j)) := fun i j h =>
    (Ico_disj h).mono (heavy_sub _ i) (heavy_sub _ j)
  have hdisjL : Pairwise (Function.onFun Disjoint Lh) := fun i j h =>
    (Ico_disj h).mono (Lh_sub i) (Lh_sub j)
  have hdisjR : Pairwise (Function.onFun Disjoint Rh) := fun i j h =>
    (Ico_disj h).mono (Rh_sub i) (Rh_sub j)
  have hL := measure_iUnion (μ := volume) hdisjL (fun j => measurableSet_Ico)
  have hR := measure_iUnion (μ := volume) hdisjR (fun j => measurableSet_Ico)
  have hH := measure_iUnion (μ := volume) hdisjH (fun j => measurableSet_heavy _ j)
  simp only [vol_Lh] at hL
  simp only [vol_Rh] at hR
  simp only [vol_heavy] at hH
  have hLR : Disjoint (⋃ j, Lh j) (⋃ j, Rh j) := by
    rw [Set.disjoint_iUnion_left]; intro i
    rw [Set.disjoint_iUnion_right]; intro j
    by_cases hij : i = j
    · subst hij; exact Lh_Rh_disj i
    · exact (Ico_disj hij).mono (Lh_sub i) (Rh_sub j)
  have hU : (⋃ j, Lh j) ∪ (⋃ j, Rh j) = Ioo (0 : ℝ) (1 / 2) := by
    rw [← iUnion_Ico, ← iUnion_union_distrib]
    congr 1; funext j
    unfold Lh Rh Gm
    exact Ico_union_Ico_eq_Ico (by linarith [G_succ_lt j]) (by linarith [G_succ_lt j])
  have htot := measure_union (μ := volume) hLR (MeasurableSet.iUnion (fun j => (measurableSet_Ico : MeasurableSet (Rh j))))
  rw [hU, Real.volume_Ioo, hL, hR] at htot
  unfold Hs
  rw [hH]
  -- `x + x = 1/2` in `ℝ≥0∞`
  set x := ∑' j, ENNReal.ofReal (dh j)
  have hx : x ≠ ⊤ := by
    intro h; rw [h] at htot; simp at htot
  have : x.toReal + x.toReal = 1 / 2 := by
    have := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add hx hx] at this
    rw [← this, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [← ENNReal.ofReal_toReal hx]
  congr 1; linarith

lemma Hs_sub (s : ℕ → Bool) : Hs s ⊆ Icc (0 : ℝ) 1 := by
  intro u hu
  unfold Hs at hu
  obtain ⟨j, hj⟩ := mem_iUnion.1 hu
  have := heavy_sub _ j hj
  have h1 := G_pos (j + 1)
  have h2 := G_le_half j
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma heavy_sub_Hs (s : ℕ → Bool) (j : ℕ) : heavy (s j) j ⊆ Hs s :=
  subset_iUnion (fun j => heavy (s j) j) j

lemma light_disj_Hs (s : ℕ → Bool) (j : ℕ) : Disjoint (light (s j) j) (Hs s) := by
  unfold Hs
  rw [Set.disjoint_iUnion_right]
  intro i
  by_cases hij : j = i
  · subst hij; exact (heavy_light_disj _ j).symm
  · exact (Ico_disj hij).mono (light_sub _ j) (heavy_sub _ i)

/-! ### Bob's density in the uniform world -/

/-- `σ_s = 2/3 + (4/3)·1_{H_s}`. -/
noncomputable def sigS (s : ℕ → Bool) (u : ℝ) : ℝ := 2 / 3 + 4 / 3 * (Hs s).indicator (fun _ => (1 : ℝ)) u

lemma measurable_sigS (s : ℕ → Bool) : Measurable (sigS s) := by
  unfold sigS
  exact measurable_const.add (measurable_const.mul
    (measurable_const.indicator (measurableSet_Hs s)))

lemma sigS_bounds (s : ℕ → Bool) (u : ℝ) : 2 / 3 ≤ sigS s u ∧ sigS s u ≤ 2 := by
  unfold sigS indicator
  split_ifs <;> constructor <;> norm_num

lemma abs_sigS_le (s : ℕ → Bool) (u : ℝ) : |sigS s u| ≤ 2 := by
  obtain ⟨h1, h2⟩ := sigS_bounds s u
  rw [abs_le]; constructor <;> linarith

lemma vol_real_Hs (s : ℕ → Bool) : volume.real (Hs s) = 1 / 4 := by
  rw [Measure.real, vol_Hs, ENNReal.toReal_ofReal (by norm_num)]

lemma integral_sigS (s : ℕ → Bool) : ∫ u in (0 : ℝ)..1, sigS s u = 1 := by
  have hI : ∫ u in (0 : ℝ)..1, (Hs s).indicator (fun _ => (1 : ℝ)) u = 1 / 4 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      integral_indicator_const _ (measurableSet_Hs s), smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply (measurableSet_Hs s),
      inter_eq_left.2 (Hs_sub s), ← Measure.real, vol_real_Hs]
  have hii : IntervalIntegrable ((Hs s).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
    ((integrable_indicator_iff (measurableSet_Hs s)).2
      (integrableOn_const (by rw [vol_Hs]; exact ENNReal.ofReal_ne_top))).intervalIntegrable
  unfold sigS
  rw [intervalIntegral.integral_add intervalIntegrable_const (hii.const_mul _),
    intervalIntegral.integral_const_mul, hI]
  simp; norm_num

lemma light_sub_I (b : Bool) (j : ℕ) : light b j ⊆ Icc (0 : ℝ) 1 := by
  intro u hu
  have := light_sub b j hu
  have h1 := G_pos (j + 1)
  have h2 := G_le_half j
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma heavy_sub_I (b : Bool) (j : ℕ) : heavy b j ⊆ Icc (0 : ℝ) 1 := by
  intro u hu
  have := heavy_sub b j hu
  have h1 := G_pos (j + 1)
  have h2 := G_le_half j
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### Alice's mass of `X ∩ Φ⁻¹(E)` -/

section Mass

variable {δ Δ : ℝ} {vA : ℝ → ℝ}

/-- `m_X(E) = ∫_X 1_E(Φ x) v_A(x) dx`. -/
noncomputable def mF (vA : ℝ → ℝ) (X E : Set ℝ) : ℝ :=
  ∫ x in X, E.indicator (fun _ => (1 : ℝ)) (Phi vA x) * vext vA x

lemma mF_int (hv : IsDensity δ Δ vA) (E : Set ℝ) (hE : MeasurableSet E) :
    Integrable (fun x => E.indicator (fun _ => (1 : ℝ)) (Phi vA x) * vext vA x) := by
  refine Integrable.bdd_mul (c := 1) (vext_integrable hv) ?_ (Filter.Eventually.of_forall (fun x => ?_))
  · exact ((measurable_const.indicator hE).comp (Phi_continuous hv).measurable).aestronglyMeasurable
  · unfold indicator; split_ifs <;> simp

lemma mF_nonneg (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (X E : Set ℝ) : 0 ≤ mF vA X E :=
  integral_nonneg (fun x => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (vext_nonneg hv hδ x))

lemma mF_union (hv : IsDensity δ Δ vA) (X : Set ℝ) {E F : Set ℝ} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hEF : Disjoint E F) : mF vA X (E ∪ F) = mF vA X E + mF vA X F := by
  unfold mF
  rw [← integral_add (mF_int hv E hE).integrableOn (mF_int hv F hF).integrableOn]
  congr 1; funext x
  rw [indicator_union_of_disjoint hEF]; ring

lemma mF_sum_le (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (X : Set ℝ) (E : ℕ → Set ℝ)
    (hEm : ∀ j, MeasurableSet (E j)) (hdisj : Pairwise (Function.onFun Disjoint E))
    (F : Set ℝ) (hF : MeasurableSet F) (hsub : ∀ j, E j ⊆ F) (M : ℕ) :
    ∑ j ∈ Finset.range M, mF vA X (E j) ≤ mF vA X F := by
  unfold mF
  rw [← integral_finsetSum _ (fun j _ => (mF_int hv (E j) (hEm j)).integrableOn)]
  apply integral_mono (integrable_finsetSum _ (fun j _ => (mF_int hv (E j) (hEm j)).integrableOn))
    (mF_int hv F hF).integrableOn
  intro x
  simp only
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (vext_nonneg hv hδ x)
  rw [← Finset.indicator_biUnion_apply (Finset.range M) E
    (fun i _ j _ h => hdisj h)]
  apply indicator_le_indicator_of_subset _ (fun _ => zero_le_one)
  intro u hu
  simp only [mem_iUnion] at hu
  obtain ⟨j, _, hj⟩ := hu
  exact hsub j hj

lemma mF_I (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (E : Set ℝ) (hE : MeasurableSet E) :
    mF vA (Icc 0 1) E = volume.real (E ∩ Icc (0 : ℝ) 1) := by
  have := transport_integral hv hδ (E.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hE) 1 (fun u => by unfold indicator; split_ifs <;> simp)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [Phi_zero, Phi_one hv, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, integral_indicator_const _ hE, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply hE, ← Measure.real] at this
  rw [← this]
  unfold mF
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp only
  unfold vext
  rw [indicator_of_mem hx]

lemma mF_I_sub (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Icc (0 : ℝ) 1) : mF vA (Icc 0 1) E = volume.real E := by
  rw [mF_I hv hδ E hE, inter_eq_left.2 hsub]

lemma mF_I_univ (hv : IsDensity δ Δ vA) (hδ : 0 < δ) : mF vA (Icc 0 1) univ = 1 := by
  rw [mF_I hv hδ univ MeasurableSet.univ, univ_inter, Real.volume_real_Icc]; norm_num

lemma pv_eq_mF (P : Set ℝ) (hP : P ⊆ Icc (0 : ℝ) 1) (hPm : NullMeasurableSet P volume) :
    pieceValue vA P = mF vA P univ := by
  unfold pieceValue mF
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem₀ hPm] with x hx
  simp [vext, indicator_of_mem (hP hx)]

lemma pvB_eq (hv : IsDensity δ Δ vA) (s : ℕ → Bool) (P : Set ℝ) (hP : P ⊆ Icc (0 : ℝ) 1)
    (hPm : NullMeasurableSet P volume) :
    pieceValue (tdens vA (sigS s)) P = 2 / 3 * mF vA P univ + 4 / 3 * mF vA P (Hs s) := by
  unfold mF
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((mF_int hv univ MeasurableSet.univ).integrableOn.const_mul _)
      ((mF_int hv (Hs s) (measurableSet_Hs s)).integrableOn.const_mul _)]
  unfold pieceValue
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem₀ hPm] with x hx
  simp only [tdens, sigS, vext, indicator_of_mem (hP hx)]
  simp only [indicator, mem_univ, if_true]
  split_ifs <;> ring

lemma mF_compl (hv : IsDensity δ Δ vA) (S : Set ℝ) (hS : NullMeasurableSet S volume) (E : Set ℝ)
    (hE : MeasurableSet E) :
    mF vA (S ∩ Icc 0 1) E + mF vA (Icc 0 1 \ S) E = mF vA (Icc 0 1) E := by
  unfold mF
  rw [inter_comm]
  exact integral_inter_add_sdiff₀ hS (mF_int hv E hE).integrableOn

/-- Alice's bit for a piece: `true` when it holds at most as much of `L_j` as of `R_j`. -/
noncomputable def abit (vA : ℝ → ℝ) (P : Set ℝ) (j : ℕ) : Bool :=
  decide (mF vA P (Lh j) ≤ mF vA P (Rh j))

/-- **Per-round bound.** If Bob weakly prefers `Q` to `P` (so Alice gets `P`), Alice's loss
against the Stackelberg value `3/4` is at least half the mismatch mass. -/
lemma round_bound (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (s : ℕ → Bool) (P Q : Set ℝ)
    (hP : P ⊆ Icc (0 : ℝ) 1) (hPm : NullMeasurableSet P volume)
    (hQ : Q ⊆ Icc (0 : ℝ) 1) (hQm : NullMeasurableSet Q volume)
    (hcomp : ∀ E, MeasurableSet E → mF vA P E + mF vA Q E = mF vA (Icc 0 1) E)
    (hpref : pieceValue (tdens vA (sigS s)) P ≤ pieceValue (tdens vA (sigS s)) Q) (M : ℕ) :
    1 / 2 * ∑ j ∈ Finset.range M, (if s j ≠ abit vA P j then dh j else 0) ≤
      3 / 4 - pieceValue vA P := by
  set H := Hs s
  have hHm : MeasurableSet H := measurableSet_Hs s
  have mIU := mF_I_univ hv hδ
  have mIH : mF vA (Icc 0 1) H = 1 / 4 := by
    rw [mF_I_sub hv hδ H hHm (Hs_sub s), vol_real_Hs]
  have hsplit : ∀ X, mF vA X univ = mF vA X H + mF vA X Hᶜ := fun X => by
    rw [← mF_union hv X hHm hHm.compl disjoint_compl_right, union_compl_self]
  have mIHc : mF vA (Icc 0 1) Hᶜ = 3 / 4 := by
    have := hsplit (Icc 0 1); linarith
  rw [pv_eq_mF P hP hPm]
  rw [pvB_eq hv s P hP hPm, pvB_eq hv s Q hQ hQm] at hpref
  have cU := hcomp univ MeasurableSet.univ
  have cH := hcomp H hHm
  have cHc := hcomp Hᶜ hHm.compl
  have hPsplit := hsplit P
  -- Bob's constraint
  have hbob : 2 * mF vA P H ≤ 3 / 4 - mF vA P univ := by linarith
  -- sums over heavy and light halves
  have S1 := mF_sum_le hv hδ P (fun j => heavy (s j) j) (fun j => measurableSet_heavy _ j)
    (fun i j h => (Ico_disj h).mono (heavy_sub _ i) (heavy_sub _ j)) H hHm
    (fun j => heavy_sub_Hs s j) M
  have S2 := mF_sum_le hv hδ Q (fun j => light (s j) j) (fun j => measurableSet_light _ j)
    (fun i j h => (Ico_disj h).mono (light_sub _ i) (light_sub _ j)) Hᶜ hHm.compl
    (fun j => (light_disj_Hs s j).subset_compl_right) M
  have hQHc : mF vA Q Hᶜ = 3 / 4 - mF vA P univ + mF vA P H := by linarith
  -- per-term bound
  have hterm : ∀ j, (if s j ≠ abit vA P j then dh j else 0) ≤
      mF vA P (heavy (s j) j) + mF vA Q (light (s j) j) := by
    intro j
    have hl : mF vA P (light (s j) j) + mF vA Q (light (s j) j) = dh j := by
      rw [hcomp _ (measurableSet_light _ j), mF_I_sub hv hδ _ (measurableSet_light _ j)
        (light_sub_I _ j), Measure.real, vol_light, ENNReal.toReal_ofReal (dh_pos j).le]
    have h1 := mF_nonneg hv hδ P (heavy (s j) j)
    have h2 := mF_nonneg hv hδ Q (light (s j) j)
    split_ifs with hne
    · unfold abit at hne
      simp only [heavy, light] at hl h1 h2 ⊢
      cases hs : s j
      · simp only [hs] at hne hl h1 h2 ⊢
        have : mF vA P (Lh j) ≤ mF vA P (Rh j) := by
          by_contra hc; exact hne (by simp [hc])
        simp only [Bool.false_eq_true, if_false] at hl h1 h2 ⊢
        linarith
      · simp only [hs] at hne hl h1 h2 ⊢
        have : ¬ mF vA P (Lh j) ≤ mF vA P (Rh j) := by
          intro hc; exact hne (by simp [hc])
        push Not at this
        simp only [if_true] at hl h1 h2 ⊢
        linarith
    · linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range M) => hterm j)
  rw [Finset.sum_add_distrib] at hsum
  linarith

lemma pieces_sub (S : measCutGame.Act) (j : Fin 2) : measCutGame.pieces S j ⊆ Icc (0 : ℝ) 1 := by
  show (if j = 0 then S.1 ∩ Icc (0 : ℝ) 1 else Icc (0 : ℝ) 1 \ S.1) ⊆ _
  split_ifs
  · exact inter_subset_right
  · exact sdiff_subset

lemma pieces_nm (S : measCutGame.Act) (j : Fin 2) :
    NullMeasurableSet (measCutGame.pieces S j) volume := by
  show NullMeasurableSet (if j = 0 then S.1 ∩ Icc (0 : ℝ) 1 else Icc (0 : ℝ) 1 \ S.1) volume
  split_ifs
  · exact S.2.inter measurableSet_Icc.nullMeasurableSet
  · exact measurableSet_Icc.nullMeasurableSet.diff S.2

lemma pieces_comp (hv : IsDensity δ Δ vA) (S : measCutGame.Act) (j : Fin 2) (E : Set ℝ)
    (hE : MeasurableSet E) :
    mF vA (measCutGame.pieces S j) E + mF vA (measCutGame.pieces S j.rev) E =
      mF vA (Icc 0 1) E := by
  have h := mF_compl hv S.1 S.2 E hE
  fin_cases j
  · exact h
  · show mF vA (Icc 0 1 \ S.1) E + mF vA (S.1 ∩ Icc 0 1) E = _
    rw [add_comm]; exact h

lemma pv_le_one (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (S : measCutGame.Act) (j : Fin 2) :
    pieceValue vA (measCutGame.pieces S j) ≤ 1 := by
  rw [pv_eq_mF _ (pieces_sub S j) (pieces_nm S j)]
  have := pieces_comp hv S j univ MeasurableSet.univ
  have h2 := mF_nonneg hv hδ (measCutGame.pieces S j.rev) univ
  rw [mF_I_univ hv hδ] at this
  linarith

lemma mF_preimage (hv : IsDensity δ Δ vA) (H E : Set ℝ) (hH : MeasurableSet H)
    (hE : MeasurableSet E) :
    mF vA (Phi vA ⁻¹' H ∩ Icc 0 1) E = mF vA (Icc 0 1) (E ∩ H) := by
  have hPm : MeasurableSet (Phi vA ⁻¹' H) := (Phi_continuous hv).measurable hH
  unfold mF
  rw [inter_comm, ← setIntegral_indicator hPm]
  congr 1; funext x
  by_cases hx : x ∈ Phi vA ⁻¹' H
  · rw [indicator_of_mem hx]
    have : Phi vA x ∈ H := hx
    by_cases hxE : Phi vA x ∈ E
    · rw [indicator_of_mem hxE, indicator_of_mem (show Phi vA x ∈ E ∩ H from ⟨hxE, this⟩)]
    · rw [indicator_of_notMem hxE, indicator_of_notMem (fun h => hxE h.1)]
  · rw [indicator_of_notMem hx]
    have : Phi vA x ∉ H := hx
    rw [indicator_of_notMem (fun h => this h.2)]; simp

/-- Alice's Stackelberg value against `v_B^s` is at least `3/4`. -/
lemma stack_ge (hv : IsDensity δ Δ vA) (hδ : 0 < δ) (s : ℕ → Bool) :
    3 / 4 ≤ stackValue measCutGame vA (tdens vA (sigS s)) := by
  set H := Hs s
  have hHm : MeasurableSet H := measurableSet_Hs s
  have hPm : MeasurableSet (Phi vA ⁻¹' H) := (Phi_continuous hv).measurable hHm
  let S0 : measCutGame.Act := ⟨Phi vA ⁻¹' H, hPm.nullMeasurableSet⟩
  have mIH : mF vA (Icc 0 1) H = 1 / 4 := by
    rw [mF_I_sub hv hδ H hHm (Hs_sub s), vol_real_Hs]
  have m0U : mF vA (measCutGame.pieces S0 0) univ = 1 / 4 := by
    show mF vA (Phi vA ⁻¹' H ∩ Icc 0 1) univ = _
    rw [mF_preimage hv H univ hHm MeasurableSet.univ, univ_inter, mIH]
  have m0H : mF vA (measCutGame.pieces S0 0) H = 1 / 4 := by
    show mF vA (Phi vA ⁻¹' H ∩ Icc 0 1) H = _
    rw [mF_preimage hv H H hHm hHm, inter_self, mIH]
  have cU := pieces_comp hv S0 0 univ MeasurableSet.univ
  have cH := pieces_comp hv S0 0 H hHm
  rw [mF_I_univ hv hδ] at cU
  rw [mIH] at cH
  have r01 : (0 : Fin 2).rev = 1 := rfl
  rw [r01] at cU cH
  have hA : pieceValue vA (measCutGame.pieces S0 1) = 3 / 4 := by
    rw [pv_eq_mF _ (pieces_sub S0 1) (pieces_nm S0 1)]; linarith
  have hB1 := pvB_eq hv s _ (pieces_sub S0 1) (pieces_nm S0 1)
  have hB0 := pvB_eq hv s _ (pieces_sub S0 0) (pieces_nm S0 0)
  have hfeas : pieceValue (tdens vA (sigS s)) (measCutGame.pieces S0 1) ≤
      pieceValue (tdens vA (sigS s)) (measCutGame.pieces S0 (1 : Fin 2).rev) := by
    have r10 : (1 : Fin 2).rev = 0 := rfl
    rw [r10, hB1, hB0]
    have : mF vA (measCutGame.pieces S0 1) H = 0 := by linarith
    rw [this, m0U, m0H]
    have : mF vA (measCutGame.pieces S0 1) univ = 3 / 4 := by linarith
    rw [this]; norm_num
  rw [← hA]
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro u ⟨a, j, _, rfl⟩
    exact pv_le_one hv hδ a j
  · exact ⟨S0, 1, hfeas, rfl⟩

end Mass

/-! ### Enumerating Alice's possible actions -/

section Enum

variable {G : CakeGame}

/-- The history Alice's strategy produces when Bob's bins are `β 0, β 1, …`. -/
def vh (SA : AliceStrategy G) (T : ℕ) (β : ℕ → Fin 2) : ℕ → List (G.Act × Fin 2)
  | 0 => []
  | t + 1 => vh SA T β t ++ [(SA T (vh SA T β t), β t)]

lemma history_eq_vh (SA : AliceStrategy G) (SB : BobStrategy G) (T t : ℕ) :
    history G SA SB T t = vh SA T (fun k => bobBin G SA SB T k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : history G SA SB T (t + 1) = history G SA SB T t ++
        [(SA T (history G SA SB T t), bobBin G SA SB T t)] := rfl
    rw [e]
    show _ = vh SA T (fun k => bobBin G SA SB T k) t ++
      [(SA T (vh SA T (fun k => bobBin G SA SB T k) t), bobBin G SA SB T t)]
    rw [← ih]

lemma vh_congr (SA : AliceStrategy G) (T : ℕ) (β β' : ℕ → Fin 2) (t : ℕ)
    (h : ∀ k < t, β k = β' k) : vh SA T β t = vh SA T β' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show vh SA T β t ++ [(SA T (vh SA T β t), β t)] = vh SA T β' t ++ [(SA T (vh SA T β' t), β' t)]
    rw [ih (fun k hk => h k (by omega)), h t (by omega)]

/-- Encoding the first `t` bins as a number below `2^t`. -/
def encB (t : ℕ) (β : ℕ → Fin 2) : ℕ := (finFunctionFinEquiv (fun k : Fin t => β k)).val

lemma encB_lt (t : ℕ) (β : ℕ → Fin 2) : encB t β < 2 ^ t := (finFunctionFinEquiv _).isLt

/-- Decoding. -/
def bitsOf (t m : ℕ) (k : ℕ) : Fin 2 :=
  if h : k < t ∧ m < 2 ^ t then (finFunctionFinEquiv.symm ⟨m, h.2⟩) ⟨k, h.1⟩ else 0

lemma bitsOf_encB (t : ℕ) (β : ℕ → Fin 2) (k : ℕ) (hk : k < t) : bitsOf t (encB t β) k = β k := by
  unfold bitsOf
  rw [dif_pos ⟨hk, encB_lt t β⟩]
  have : (⟨encB t β, encB_lt t β⟩ : Fin (2 ^ t)) = finFunctionFinEquiv (fun k : Fin t => β k) := rfl
  rw [this, Equiv.symm_apply_apply]

/-- The code of (horizon `T`, round `t < T`, bins `m < 2^t`, bin `j < 2`). -/
def codeI (T t m j : ℕ) : ℕ := 2 ^ (T + 1) + (2 * (2 ^ t + m) + j)

def dT (i : ℕ) : ℕ := Nat.log 2 i - 1
def dRest (i : ℕ) : ℕ := i - 2 ^ (dT i + 1)
def dJ (i : ℕ) : ℕ := dRest i % 2
def dW (i : ℕ) : ℕ := dRest i / 2
def dt (i : ℕ) : ℕ := Nat.log 2 (dW i)
def dM (i : ℕ) : ℕ := dW i - 2 ^ dt i

lemma code_rest_lt (T t m j : ℕ) (ht : t < T) (hm : m < 2 ^ t) (hj : j < 2) :
    2 * (2 ^ t + m) + j < 2 ^ (T + 1) := by
  have h1 : 2 ^ (t + 1) ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) ht
  have h2 : 2 ^ (T + 1) = 2 * 2 ^ T := by ring
  have h3 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  omega

lemma codeI_lt (T t m j : ℕ) (ht : t < T) (hm : m < 2 ^ t) (hj : j < 2) :
    codeI T t m j < 2 ^ (T + 2) := by
  have := code_rest_lt T t m j ht hm hj
  unfold codeI
  have : 2 ^ (T + 2) = 2 * 2 ^ (T + 1) := by ring
  omega

lemma decode_codeI (T t m j : ℕ) (ht : t < T) (hm : m < 2 ^ t) (hj : j < 2) :
    dT (codeI T t m j) = T ∧ dt (codeI T t m j) = t ∧ dM (codeI T t m j) = m ∧
      dJ (codeI T t m j) = j := by
  have hr := code_rest_lt T t m j ht hm hj
  have hlog : Nat.log 2 (codeI T t m j) = T + 1 := by
    rw [Nat.log_eq_iff (Or.inl (by omega))]
    unfold codeI
    constructor
    · omega
    · have : 2 ^ (T + 1 + 1) = 2 * 2 ^ (T + 1) := by ring
      omega
  have hdT : dT (codeI T t m j) = T := by unfold dT; rw [hlog]; omega
  have hrest : dRest (codeI T t m j) = 2 * (2 ^ t + m) + j := by
    unfold dRest; rw [hdT]; unfold codeI; omega
  have hJ : dJ (codeI T t m j) = j := by unfold dJ; rw [hrest]; omega
  have hW : dW (codeI T t m j) = 2 ^ t + m := by unfold dW; rw [hrest]; omega
  have hdt : dt (codeI T t m j) = t := by
    unfold dt; rw [hW, Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
    constructor
    · omega
    · have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      omega
  refine ⟨hdT, hdt, ?_, hJ⟩
  unfold dM; rw [hW, hdt]; omega

def finOf (j : ℕ) : Fin 2 := if j = 0 then 0 else 1

lemma finOf_val (j : Fin 2) : finOf (j : ℕ) = j := by
  fin_cases j <;> rfl

end Enum

/-! ### Numerics -/

lemma Gdiff_ge (j : ℕ) :
    1 / (((j : ℝ) + 2) * (Real.log ((j : ℝ) + 2) + 2) ^ 2) ≤ G j - G (j + 1) := by
  unfold G
  have hb : Real.log (((j + 1 : ℕ) : ℝ) + 1) = Real.log ((j : ℝ) + 2) := by push_cast; ring_nf
  rw [hb]
  set a := Real.log ((j : ℝ) + 1)
  set b := Real.log ((j : ℝ) + 2)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ha0 : 0 ≤ a := log_succ_nonneg j
  have hab : 1 / ((j : ℝ) + 2) ≤ b - a := by
    have h1 : b - a = Real.log (((j : ℝ) + 2) / ((j : ℝ) + 1)) := by
      rw [Real.log_div (by positivity) (by positivity)]
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < ((j : ℝ) + 2) / ((j : ℝ) + 1) by positivity)
    rw [h1]
    refine le_trans (le_of_eq ?_) h2
    field_simp; ring
  have hba : 0 ≤ b - a := le_trans (by positivity) hab
  have hb0 : 0 ≤ b := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  have hnum : 1 * (b + 2) - (a + 2) * 1 = b - a := by ring
  rw [hnum]
  calc 1 / (((j : ℝ) + 2) * (b + 2) ^ 2) = (1 / ((j : ℝ) + 2)) / ((b + 2) ^ 2) := by
        rw [div_div]
    _ ≤ (b - a) / ((b + 2) ^ 2) := div_le_div_of_nonneg_right hab (by positivity)
    _ ≤ (b - a) / ((a + 2) * (b + 2)) := by
        apply div_le_div_of_nonneg_left hba (by positivity)
        nlinarith

lemma Gdiff_ge' (j : ℕ) (N : ℝ) (hN : (j : ℝ) + 2 ≤ N) :
    1 / (N * (Real.log N + 2) ^ 2) ≤ G j - G (j + 1) := by
  refine le_trans ?_ (Gdiff_ge j)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hl0 : 0 ≤ Real.log ((j : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hll : Real.log ((j : ℝ) + 2) ≤ Real.log N := Real.log_le_log (by positivity) hN
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul hN (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
    (by linarith)

lemma exp_two_lt : Real.exp 2 < 7.4 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

lemma log_bound (T : ℕ) (hT : 100 ≤ T) (n : ℕ) (hn1 : 1 ≤ n) (hnT : n ≤ T) :
    Real.log (10 * (n : ℝ) + 1) + 2 ≤ 2 * Real.log T := by
  have hTr : (100 : ℝ) ≤ T := by exact_mod_cast hT
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnTr : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have h1 : Real.log (10 * (n : ℝ) + 1) ≤ Real.log (11 * T) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (11 * (T : ℝ)) = Real.log 11 + Real.log T :=
    Real.log_mul (by norm_num) (by positivity)
  have h3 : Real.log 11 + 2 ≤ Real.log T := by
    have : Real.log 11 + 2 = Real.log (11 * Real.exp 2) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp]
    rw [this]
    apply Real.log_le_log (by positivity)
    have := exp_two_lt
    linarith
  linarith

/-- **Theorem 1** (measurable-cut game, myopic Bob): Alice's regret is `Ω(T / log² T)`. -/
theorem theorem_1' : ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∀ vA : ℝ → ℝ, IsDensity δ Δ vA → ∀ SA : AliceStrategy measCutGame,
        ∃ vB : ℝ → ℝ, IsDensity (2 * δ / 3) (2 * Δ) vB ∧
          ∀ T : ℕ, T₀ ≤ T → ∀ SB : BobStrategy measCutGame, IsMyopic measCutGame vB SB →
            C * (T : ℝ) / Real.log (T : ℝ) ^ 2 ≤ regA measCutGame vA vB SA SB T := by
  obtain ⟨n₀, _, hL3⟩ := lemma_3
  refine ⟨1 / 352, by norm_num, max (2 * n₀) 100, ?_⟩
  intro δ Δ hδ hδΔ vA hvA SA
  classical
  let a : ℕ → ℕ → Bool := fun i => abit vA (measCutGame.pieces
    (SA (dT i) (vh SA (dT i) (bitsOf (dt i) (dM i)) (dt i))) (finOf (dJ i)))
  obtain ⟨s, hs⟩ := hL3 a
  refine ⟨tdens vA (sigS s), ?_, ?_⟩
  · have := tdens_isDensity hvA hδ (sigS s) (measurable_sigS s) 2 (abs_sigS_le s) (2 / 3) 2
      (by norm_num) (fun u _ => sigS_bounds s u) (integral_sigS s)
    rwa [show δ * (2 / 3) = 2 * δ / 3 by ring, show Δ * 2 = 2 * Δ by ring] at this
  intro T hT SB hmy
  have hT100 : 100 ≤ T := le_of_max_le_right hT
  have hTn0 : 2 * n₀ ≤ T := le_of_max_le_left hT
  set n := 2 ^ (Nat.log 2 T) with hn
  have hnT : n ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hTn : T < 2 * n := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) T
    rw [pow_succ] at this; omega
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hnn0 : n₀ ≤ n := by omega
  set N' : ℝ := 10 * (n : ℝ) + 1 with hN'
  set D : ℝ := 1 / (N' * (Real.log N' + 2) ^ 2) with hD
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN'pos : 0 < N' := by positivity
  have hL0 : 0 ≤ Real.log N' := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ D := by positivity
  have hround : ∀ t < T, (n : ℝ) * D / 8 ≤ 3 / 4 - aliceUtil measCutGame vA SA SB T t := by
    intro t ht
    set β : ℕ → Fin 2 := fun k => bobBin measCutGame SA SB T k with hβ
    set x := aliceAct measCutGame SA SB T t with hx
    set P := measCutGame.pieces x (β t).rev with hP
    set Q := measCutGame.pieces x (β t) with hQ
    have hpref : pieceValue (tdens vA (sigS s)) P ≤ pieceValue (tdens vA (sigS s)) Q :=
      hmy T (history measCutGame SA SB T t) x
    have hcomp : ∀ E, MeasurableSet E → mF vA P E + mF vA Q E = mF vA (Icc 0 1) E := by
      intro E hE
      have := pieces_comp hvA x (β t).rev E hE
      rwa [Fin.rev_rev] at this
    have hrb := round_bound hvA hδ s P Q (pieces_sub _ _) (pieces_nm _ _) (pieces_sub _ _)
      (pieces_nm _ _) hcomp hpref (10 * n)
    set i := codeI T t (encB t β) ((β t).rev : ℕ) with hi_def
    have hdec := decode_codeI T t (encB t β) ((β t).rev : ℕ) ht (encB_lt t β) (Fin.isLt _)
    have hxv : SA T (vh SA T (bitsOf t (encB t β)) t) = x := by
      rw [vh_congr SA T _ β t (fun k hk => bitsOf_encB t β k hk)]
      show _ = SA T (history measCutGame SA SB T t)
      rw [history_eq_vh]
    have hai : a i = abit vA P := by
      show abit vA (measCutGame.pieces (SA (dT i) (vh SA (dT i) (bitsOf (dt i) (dM i)) (dt i)))
        (finOf (dJ i))) = abit vA P
      rw [hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, finOf_val, hxv]
    have hi : i < 2 * 2 ^ (2 * n) := by
      have h1 := codeI_lt T t (encB t β) ((β t).rev : ℕ) ht (encB_lt t β) (Fin.isLt _)
      have h2 : 2 ^ (T + 2) ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by ring
      omega
    have hcard := hs n hnn0 ⟨Nat.log 2 T, rfl⟩ i hi
    rw [hai] at hcard
    have hsum : (n : ℝ) / 2 * (D / 2) ≤ ∑ j ∈ Finset.range (10 * n),
        (if s j ≠ abit vA P j then dh j else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have h1 : ∀ j ∈ (Finset.range (10 * n)).filter (fun j => s j ≠ abit vA P j), D / 2 ≤ dh j := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        have : (j : ℝ) + 2 ≤ N' := by
          have : (j : ℝ) + 1 ≤ 10 * (n : ℝ) := by exact_mod_cast hj.1
          linarith
        have := Gdiff_ge' j N' this
        unfold dh; rw [hD]; linarith
      have := Finset.card_nsmul_le_sum _ _ _ h1
      rw [nsmul_eq_mul] at this
      exact le_trans (mul_le_mul_of_nonneg_right hcard (by positivity)) this
    have hu : aliceUtil measCutGame vA SA SB T t = pieceValue vA P := rfl
    rw [hu]
    linarith
  -- the per-round constant
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hfinal : 1 / (352 * Real.log T ^ 2) ≤ (n : ℝ) * D / 8 := by
    have hlb := log_bound T hT100 n hn1 hnT
    have hN11 : N' ≤ 11 * n := by rw [hN']; linarith
    have hDlow : 1 / (11 * (n : ℝ) * (4 * Real.log T ^ 2)) ≤ D := by
      rw [hD]
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul hN11 _ (by positivity) (by positivity)
      have : (Real.log N' + 2) ^ 2 ≤ (2 * Real.log T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by rw [hN']; exact hlb) 2
      nlinarith
    have : (n : ℝ) * (1 / (11 * (n : ℝ) * (4 * Real.log T ^ 2))) / 8 = 1 / (352 * Real.log T ^ 2) := by
      field_simp; ring
    rw [← this]
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have := mul_le_mul_of_nonneg_left hDlow hn0
    linarith
  have hstack := stack_ge hvA hδ s
  unfold regA
  calc 1 / 352 * (T : ℝ) / Real.log T ^ 2 = ∑ _t ∈ Finset.range T, 1 / (352 * Real.log T ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ ≤ ∑ t ∈ Finset.range T, (stackValue measCutGame vA (tdens vA (sigS s)) -
          aliceUtil measCutGame vA SA SB T t) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_range] at ht
        have := hround t ht
        linarith

end Aux

end DuelingMultiPieces

open DuelingMultiPieces MeasureTheory Set in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∀ vA : ℝ → ℝ, IsDensity δ Δ vA → ∀ SA : AliceStrategy measCutGame,
        ∃ vB : ℝ → ℝ, IsDensity (2 * δ / 3) (2 * Δ) vB ∧
          ∀ T : ℕ, T₀ ≤ T → ∀ SB : BobStrategy measCutGame, IsMyopic measCutGame vB SB →
            C * (T : ℝ) / Real.log (T : ℝ) ^ 2 ≤ regA measCutGame vA vB SA SB T :=
  DuelingMultiPieces.Aux.theorem_1'
