-- Prove2me | solution 1 for HighUncertHT.Game.betaStar_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:23:42.27552+00:00
-- url     : https://prove2.me/submissions/8d4eb3ea-4047-4068-8637-0d99f28ef238

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority

namespace HighUncertHT.Game
open MeasureTheory

namespace PrioCore

variable {L : ℕ} (S : Setting L) (n : ℕ) (a : ControlPath L)

/-- decision time of the `m`-th decision -/
noncomputable abbrev τ (m : ℕ) : ℝ := (priorityState S n a m).decisionTime S n
noncomputable abbrev fr (m : ℕ) : ℝ := (priorityState S n a m).free
noncomputable abbrev ch (m : ℕ) : Fin L := (priorityState S n a m).chosen S n
noncomputable abbrev nx (m : ℕ) (ℓ : Fin L) : ℕ := (priorityState S n a m).next ℓ

lemma fr_zero : fr S n a 0 = 0 := rfl

lemma nx_zero (ℓ : Fin L) : nx S n a 0 ℓ = 1 := rfl

lemma fr_succ (m : ℕ) : fr S n a (m + 1) = τ S n a m + jobSize a (nx S n a m (ch S n a m)) (ch S n a m) / n := rfl

lemma nx_succ (m : ℕ) (ℓ : Fin L) :
    nx S n a (m + 1) ℓ = if ℓ = ch S n a m then nx S n a m ℓ + 1 else nx S n a m ℓ := by
  show Function.update _ _ _ ℓ = _
  rw [Function.update_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma fr_le_τ (m : ℕ) : fr S n a m ≤ τ S n a m := le_max_left _ _

lemma lt_nx_of_lt_τ (m : ℕ) {s : ℝ} (h1 : fr S n a m ≤ s) (h2 : s < τ S n a m) (ℓ : Fin L) :
    s < (nx S n a m ℓ : ℝ) / n := by
  have h3 : s < Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩
      (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n) := by
    rcases lt_max_iff.1 h2 with h | h
    · exact absurd h1 (not_le.2 h)
    · exact h
  exact (Finset.lt_inf'_iff _).1 h3 ℓ (Finset.mem_univ _)

lemma chosen_le_τ (m : ℕ) : (nx S n a m (ch S n a m) : ℝ) / n ≤ τ S n a m := by
  have := Finset.max'_mem (Finset.univ.filter (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n ≤
    (priorityState S n a m).decisionTime S n)) (by
      obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
        ⟨S.first, Finset.mem_univ _⟩ (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n)
      exact ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓ.symm.le.trans (le_max_right _ _)⟩⟩)
  exact (Finset.mem_filter.1 this).2

lemma le_chosen (m : ℕ) (ℓ : Fin L) (h : (nx S n a m ℓ : ℝ) / n ≤ τ S n a m) : ℓ ≤ ch S n a m :=
  Finset.le_max' (Finset.univ.filter (fun ℓ => ((priorityState S n a m).next ℓ : ℝ) / n ≤
    (priorityState S n a m).decisionTime S n)) ℓ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

lemma jobSize_nonneg {n : ℕ} {a : ControlPath L} (ha : a ∈ pathSpace S n) (k : ℕ) (ℓ : Fin L) :
    0 ≤ jobSize a k ℓ := (ha (k - 1)).2 ℓ

variable {S n a}

lemma τ_le_fr_succ (_hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : τ S n a m ≤ fr S n a (m + 1) := by
  rw [fr_succ]
  have : (0 : ℝ) ≤ jobSize a (nx S n a m (ch S n a m)) (ch S n a m) / n :=
    div_nonneg (jobSize_nonneg S ha _ _) (Nat.cast_nonneg _)
  linarith

lemma τ_le_τ_succ (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : τ S n a m ≤ τ S n a (m + 1) :=
  (τ_le_fr_succ hn ha m).trans (fr_le_τ S n a _)

lemma τ_mono (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) : Monotone (τ S n a) :=
  monotone_nat_of_le_succ (τ_le_τ_succ hn ha)

lemma fr_mono (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) : Monotone (fr S n a) :=
  monotone_nat_of_le_succ (fun m => (fr_le_τ S n a m).trans (τ_le_fr_succ hn ha m))

lemma fr_nonneg (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : 0 ≤ fr S n a m :=
  (fr_zero S n a).symm.le.trans (fr_mono hn ha (Nat.zero_le m))

lemma τ_nonneg (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) : 0 ≤ τ S n a m :=
  (fr_nonneg hn ha m).trans (fr_le_τ S n a m)

lemma fr_succ_le_τ (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {m m' : ℕ} (h : m < m') :
    fr S n a (m + 1) ≤ τ S n a m' :=
  (fr_le_τ S n a _).trans (τ_mono hn ha h)

lemma nx_pos (m : ℕ) (ℓ : Fin L) : 1 ≤ nx S n a m ℓ := by
  induction m with
  | zero => simp [nx_zero]
  | succ m ih => rw [nx_succ]; split_ifs <;> omega

lemma npos (hn : 1 ≤ n) : (0 : ℝ) < n := by exact_mod_cast hn

/-- served-count bound: `next_m ℓ - 1 ≤ n τ_m`. -/
lemma nx_sub_one_le (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) (ℓ : Fin L) :
    (nx S n a m ℓ : ℝ) - 1 ≤ n * τ S n a m := by
  have hn' := npos hn
  induction m with
  | zero =>
    rw [nx_zero]; simp only [Nat.cast_one, sub_self]
    exact mul_nonneg hn'.le (τ_nonneg hn ha 0)
  | succ m ih =>
    have hτ := τ_le_τ_succ hn ha m
    rw [nx_succ]
    split_ifs with h
    · subst h
      have := chosen_le_τ S n a m
      rw [div_le_iff₀ hn'] at this
      push_cast
      nlinarith
    · nlinarith

lemma nx_succ_sub_one_le (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (m : ℕ) (ℓ : Fin L) :
    (nx S n a (m + 1) ℓ : ℝ) - 1 ≤ n * τ S n a m := by
  have hn' := npos hn
  rw [nx_succ]
  split_ifs with h
  · subst h
    have := chosen_le_τ S n a m
    rw [div_le_iff₀ hn'] at this
    push_cast
    linarith
  · exact nx_sub_one_le hn ha m ℓ

lemma sum_nx (m : ℕ) : ∑ ℓ, nx S n a m ℓ = m + L := by
  induction m with
  | zero => simp [nx_zero]
  | succ m ih =>
    simp_rw [nx_succ]
    rw [Finset.sum_ite, Finset.filter_eq' Finset.univ (ch S n a m)]
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ => ℓ = ch S n a m)
      (fun ℓ => nx S n a m ℓ)
    rw [Finset.filter_eq' Finset.univ (ch S n a m)] at h1
    simp only [Finset.mem_univ, if_true, Finset.sum_singleton] at h1 ⊢
    omega

lemma exists_τ_gt (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) : ∃ M, t < τ S n a M := by
  have hn' := npos hn
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast S.one_le_L
  obtain ⟨M, hM⟩ := exists_nat_gt (L * n * t)
  refine ⟨M, ?_⟩
  have key : (M : ℝ) ≤ L * (n * τ S n a M) := by
    have h1 : ((∑ ℓ, nx S n a M ℓ : ℕ) : ℝ) = M + L := by exact_mod_cast sum_nx M
    have h2 : ∑ ℓ : Fin L, ((nx S n a M ℓ : ℝ) - 1) ≤ ∑ ℓ : Fin L, (n * τ S n a M) :=
      Finset.sum_le_sum fun ℓ _ => nx_sub_one_le hn ha M ℓ
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h1] at h2
    simpa using h2
  by_contra hcon
  push Not at hcon
  have : L * (n * τ S n a M) ≤ L * n * t := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hcon (by positivity)
  linarith


/-- the clipped length `|[x, y) ∩ [0, t]|` -/
def clip (t x y : ℝ) : ℝ := min y t - min x t

lemma clip_nonneg {t x y : ℝ} (h : x ≤ y) : 0 ≤ clip t x y := by
  unfold clip; have := min_le_min_right t h; linarith

lemma clip_mono {s t x y : ℝ} (h : x ≤ y) (hst : s ≤ t) : clip s x y ≤ clip t x y := by
  unfold clip; simp only [min_def]; split_ifs <;> linarith

lemma clip_add (t x y z : ℝ) : clip t x y + clip t y z = clip t x z := by unfold clip; ring

lemma volume_piece {t x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    volume (Set.Icc 0 t ∩ Set.Ico x y) = ENNReal.ofReal (clip t x y) := by
  unfold clip
  rcases le_or_gt x t with hxt | hxt
  · rw [min_eq_left hxt]
    apply le_antisymm
    · calc volume (Set.Icc 0 t ∩ Set.Ico x y) ≤ volume (Set.Icc x (min y t)) := by
            apply measure_mono
            intro s ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩
            exact ⟨h3, le_min h4.le h2⟩
        _ = _ := Real.volume_Icc
    · calc ENNReal.ofReal (min y t - x) = volume (Set.Ico x (min y t)) := Real.volume_Ico.symm
        _ ≤ _ := by
            apply measure_mono
            intro s ⟨h3, h4⟩
            exact ⟨⟨hx.trans h3, h4.le.trans (min_le_right _ _)⟩, ⟨h3, h4.trans_le (min_le_left _ _)⟩⟩
  · have e1 : min x t = t := min_eq_right hxt.le
    have e2 : min y t = t := min_eq_right (hxt.le.trans hxy)
    rw [e1, e2, sub_self, ENNReal.ofReal_zero]
    apply measure_mono_null (t := ∅) _ measure_empty
    intro s ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
    exact absurd (h3.trans h2) (not_le.2 hxt)

lemma serviceInterval_eq (m : ℕ) :
    serviceInterval S n a m = Set.Ico (τ S n a m) (fr S n a (m + 1)) := rfl

/-- **Representation of `β*ⁿ`** as a finite sum of clipped service lengths. -/
lemma betaStar_eq_sum (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM : t ≤ τ S n a M) (ℓ : Fin L) :
    betaStar S n a t ℓ = ∑ m ∈ (Finset.range M).filter (fun m => ch S n a m = ℓ),
      clip t (τ S n a m) (fr S n a (m + 1)) := by
  set F := ⋃ m ∈ (Finset.range M).filter (fun m => ch S n a m = ℓ),
      Set.Icc 0 t ∩ Set.Ico (τ S n a m) (fr S n a (m + 1)) with hF
  have hU : volume (Set.Icc 0 t ∩
      ⋃ m ∈ {m : ℕ | (priorityState S n a m).chosen S n = ℓ}, serviceInterval S n a m) = volume F := by
    apply le_antisymm
    · calc _ ≤ volume (F ∪ {t}) := by
            apply measure_mono
            intro s ⟨hs, hs2⟩
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, serviceInterval_eq] at hs2
            obtain ⟨m, hm, hsm⟩ := hs2
            by_cases hmM : m < M
            · left
              simp only [hF, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
              exact ⟨m, ⟨hmM, hm⟩, hs, hsm⟩
            · right
              have := τ_mono hn ha (not_lt.1 hmM)
              exact le_antisymm hs.2 (hM.trans (this.trans hsm.1))
        _ ≤ volume F + volume ({t} : Set ℝ) := measure_union_le _ _
        _ = volume F := by rw [Real.volume_singleton, add_zero]
    · apply measure_mono
      intro s hs
      simp only [hF, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hs
      obtain ⟨m, ⟨_, hm⟩, hs1, hs2⟩ := hs
      refine ⟨hs1, ?_⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, serviceInterval_eq]
      exact ⟨m, hm, hs2⟩
  unfold betaStar
  rw [hU, hF, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro m _
      rw [volume_piece (τ_nonneg hn ha m) (τ_le_fr_succ hn ha m),
        ENNReal.toReal_ofReal (clip_nonneg (τ_le_fr_succ hn ha m))]
    · intro m _
      rw [volume_piece (τ_nonneg hn ha m) (τ_le_fr_succ hn ha m)]
      exact ENNReal.ofReal_ne_top
  · intro i _ j _ hij
    have key : ∀ i j, i < j → Disjoint (Set.Icc 0 t ∩ Set.Ico (τ S n a i) (fr S n a (i + 1)))
        (Set.Icc 0 t ∩ Set.Ico (τ S n a j) (fr S n a (j + 1))) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro s ⟨_, _, h1⟩ ⟨_, h2, _⟩
      exact absurd (h2.trans_lt h1) (not_lt.2 (fr_succ_le_τ hn ha hij))
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  · intro m _
    exact measurableSet_Icc.inter measurableSet_Ico


lemma sum_betaStar (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM : t ≤ τ S n a M) :
    ∑ ℓ, betaStar S n a t ℓ = ∑ m ∈ Finset.range M, clip t (τ S n a m) (fr S n a (m + 1)) := by
  simp_rw [betaStar_eq_sum hn ha hM]
  exact Finset.sum_fiberwise (Finset.range M) (fun m => ch S n a m) _

lemma telescope (t : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, (clip t (fr S n a m) (τ S n a m) + clip t (τ S n a m) (fr S n a (m + 1)))
      = clip t 0 (fr S n a M) := by
  simp_rw [clip_add]
  unfold clip
  rw [Finset.sum_range_sub (fun m => min (fr S n a m) t), fr_zero]

lemma incr_bounds (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∀ ℓ, 0 ≤ betaStar S n a t ℓ - betaStar S n a s ℓ) ∧
    ∑ ℓ, (betaStar S n a t ℓ - betaStar S n a s ℓ) ≤ t - s := by
  obtain ⟨M, hM⟩ := exists_τ_gt hn ha t
  have hMs : s ≤ τ S n a M := hst.trans hM.le
  constructor
  · intro ℓ
    rw [betaStar_eq_sum hn ha hM.le, betaStar_eq_sum hn ha hMs, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun m _ => sub_nonneg.2 (clip_mono (τ_le_fr_succ hn ha m) hst)
  · rw [Finset.sum_sub_distrib, sum_betaStar hn ha hM.le, sum_betaStar hn ha hMs,
      ← Finset.sum_sub_distrib]
    have h1 := telescope (S := S) (n := n) (a := a) t M
    have h2 := telescope (S := S) (n := n) (a := a) s M
    have h3 : ∑ m ∈ Finset.range M, (clip t (τ S n a m) (fr S n a (m + 1)) -
        clip s (τ S n a m) (fr S n a (m + 1))) ≤
        ∑ m ∈ Finset.range M,
          ((clip t (fr S n a m) (τ S n a m) + clip t (τ S n a m) (fr S n a (m + 1))) -
          (clip s (fr S n a m) (τ S n a m) + clip s (τ S n a m) (fr S n a (m + 1)))) := by
      apply Finset.sum_le_sum
      intro m _
      have := clip_mono (fr_le_τ S n a m) hst
      linarith
    have h4 : ∑ m ∈ Finset.range M,
          ((clip t (fr S n a m) (τ S n a m) + clip t (τ S n a m) (fr S n a (m + 1))) -
          (clip s (fr S n a m) (τ S n a m) + clip s (τ S n a m) (fr S n a (m + 1)))) =
        clip t 0 (fr S n a M) - clip s 0 (fr S n a M) := by
      rw [Finset.sum_sub_distrib, h1, h2]
    rw [h4] at h3
    refine h3.trans ?_
    unfold clip
    have := fr_nonneg hn ha M
    simp only [min_def]; split_ifs <;> linarith

theorem betaStar_lipSim (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) : LipSim (betaStar S n a) := by
  refine ⟨fun ℓ => ?_, fun s t hs hst => ?_⟩
  · unfold betaStar
    have : volume (Set.Icc (0 : ℝ) 0 ∩
        ⋃ m ∈ {m : ℕ | (priorityState S n a m).chosen S n = ℓ}, serviceInterval S n a m) = 0 :=
      measure_mono_null Set.inter_subset_left (by simp)
    rw [this, ENNReal.toReal_zero]
  · obtain ⟨h1, h2⟩ := incr_bounds hn ha hs hst.le
    have hpos : 0 < t - s := sub_pos.2 hst
    have hle : ∀ ℓ, betaStar S n a t ℓ - betaStar S n a s ℓ ≤ t - s := by
      intro ℓ
      refine le_trans ?_ h2
      exact Finset.single_le_sum (f := fun ℓ => betaStar S n a t ℓ - betaStar S n a s ℓ)
        (fun ℓ _ => h1 ℓ) (Finset.mem_univ ℓ)
    refine ⟨fun ℓ => ⟨div_nonneg (h1 ℓ) hpos.le, (div_le_one hpos).2 (hle ℓ)⟩, ?_⟩
    rw [← Finset.sum_div]
    exact (div_le_one hpos).2 h2


lemma served_sum (M : ℕ) (ℓ : Fin L) :
    ∑ m ∈ (Finset.range M).filter (fun m => ch S n a m = ℓ), jobSize a (nx S n a m ℓ) ℓ =
      ∑ i ∈ Finset.range (nx S n a M ℓ - 1), (a i).2 ℓ := by
  induction M with
  | zero => simp [nx_zero]
  | succ M ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hpos := nx_pos (S := S) (n := n) (a := a) M ℓ
    split_ifs with h
    · rw [Finset.sum_insert (by simp), ih, nx_succ, if_pos h.symm]
      have e : nx S n a M ℓ + 1 - 1 = (nx S n a M ℓ - 1) + 1 := by omega
      rw [e, Finset.sum_range_succ, add_comm]
      unfold jobSize
      rfl
    · rw [ih, nx_succ, if_neg (Ne.symm h)]

lemma work_eq (hn : 1 ≤ n) (m : ℕ) :
    (n : ℝ) * (fr S n a (m + 1) - τ S n a m) = jobSize a (nx S n a m (ch S n a m)) (ch S n a m) := by
  rw [fr_succ]; field_simp [(npos hn).ne']; ring

lemma n_mul_betaStar_le (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM : t ≤ τ S n a M) (hM' : ∀ m < M, τ S n a m ≤ t) (ℓ : Fin L) :
    (n : ℝ) * betaStar S n a t ℓ ≤ ∑ i ∈ Finset.range (nx S n a M ℓ - 1), (a i).2 ℓ := by
  rw [betaStar_eq_sum hn ha hM, ← served_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨hmM, hch⟩ := hm
  have hw := work_eq (S := S) (a := a) hn m
  rw [hch] at hw
  rw [← hw]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold clip
  rw [min_eq_left (hM' m hmM)]
  linarith [min_le_left (fr S n a (m + 1)) t]

lemma nx_sub_one_le_floor (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} {M : ℕ}
    (hM' : ∀ m < M, τ S n a m ≤ t) (ℓ : Fin L) : nx S n a M ℓ - 1 ≤ ⌊(n : ℝ) * t⌋₊ := by
  cases M with
  | zero => simp [nx_zero]
  | succ k =>
    apply Nat.le_floor
    have h1 := nx_succ_sub_one_le hn ha k ℓ
    have h2 := hM' k (Nat.lt_succ_self k)
    have hp := nx_pos (S := S) (n := n) (a := a) (k + 1) ℓ
    rw [Nat.cast_sub hp, Nat.cast_one]
    nlinarith [npos hn]

lemma exists_first (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) :
    ∃ M, t ≤ τ S n a M ∧ ∀ m < M, τ S n a m ≤ t := by
  classical
  have hex : ∃ M, t ≤ τ S n a M := (exists_τ_gt hn ha t).imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm => ?_⟩
  exact (not_le.1 (Nat.find_min hex hm)).le

theorem betaStar_nonneg (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) (ℓ : Fin L) :
    0 ≤ arrivals n a t ℓ - n * betaStar S n a t ℓ := by
  obtain ⟨M, hM, hM'⟩ := exists_first hn ha t
  have h1 := n_mul_betaStar_le hn ha hM hM' ℓ
  have h2 : ∑ i ∈ Finset.range (nx S n a M ℓ - 1), (a i).2 ℓ ≤ arrivals n a t ℓ := by
    unfold arrivals
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_subset_range.2 (nx_sub_one_le_floor hn ha hM' ℓ)
    · intro i _ _; exact (ha i).2 ℓ
  linarith


/-- idle time up to `t` along the first `M` decisions -/
noncomputable def idle (S : Setting L) (n : ℕ) (a : ControlPath L) (t : ℝ) (M : ℕ) : ℝ := ∑ m ∈ Finset.range M, clip t (fr S n a m) (τ S n a m)

lemma idle_nonneg (S : Setting L) (n : ℕ) (a : ControlPath L) (t : ℝ) (M : ℕ) : 0 ≤ idle S n a t M :=
  Finset.sum_nonneg fun m _ => clip_nonneg (fr_le_τ S n a m)

lemma idle_mono (S : Setting L) (n : ℕ) (a : ControlPath L) {s t : ℝ} (hst : s ≤ t) (M : ℕ) : idle S n a s M ≤ idle S n a t M :=
  Finset.sum_le_sum fun m _ => clip_mono (fr_le_τ S n a m) hst

lemma sum_betaStar_eq_sub_idle (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} (ht : 0 ≤ t) {M : ℕ}
    (hM : t ≤ fr S n a M) : ∑ ℓ, betaStar S n a t ℓ = t - idle S n a t M := by
  rw [sum_betaStar hn ha (hM.trans (fr_le_τ S n a M))]
  have h := telescope (S := S) (n := n) (a := a) t M
  rw [Finset.sum_add_distrib] at h
  unfold idle
  have : clip t 0 (fr S n a M) = t := by
    unfold clip; rw [min_eq_right hM, min_eq_left ht, sub_zero]
  linarith

lemma exists_fr_ge (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) (t : ℝ) : ∃ M, t ≤ fr S n a M := by
  obtain ⟨M, hM⟩ := exists_τ_gt hn ha t
  exact ⟨M + 1, hM.le.trans (τ_le_fr_succ hn ha M)⟩

lemma arrivals_nonneg (ha : a ∈ pathSpace S n) (s : ℝ) (ℓ : Fin L) : 0 ≤ arrivals n a s ℓ :=
  Finset.sum_nonneg fun i _ => (ha i).2 ℓ

theorem betaStar_workConserving (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ℓ, betaStar S n a t ℓ =
      t - skorokhodΓ₂ (fun s => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a s ℓ - s) t := by
  have hn' := npos hn
  obtain ⟨M, hM⟩ := exists_fr_ge hn ha t
  rw [sum_betaStar_eq_sub_idle hn ha ht hM]
  congr 1
  set ψ : ℝ → ℝ := fun s => (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a s ℓ - s with hψ
  have : Nonempty (Set.Icc (0 : ℝ) t) := ⟨⟨0, le_refl _, ht⟩⟩
  have hbdd : BddAbove (Set.range fun s : Set.Icc (0 : ℝ) t => max (-ψ s) 0) := by
    refine ⟨t, ?_⟩
    rintro _ ⟨⟨s, hs0, hst⟩, rfl⟩
    apply max_le _ ht
    have : 0 ≤ (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a s ℓ :=
      mul_nonneg (inv_nonneg.2 hn'.le) (Finset.sum_nonneg fun ℓ _ => arrivals_nonneg ha s ℓ)
    simp only [hψ]; linarith
  -- each value of the sup is at most the idle time
  have hval : ∀ s : Set.Icc (0 : ℝ) t, max (-ψ s) 0 ≤ idle S n a t M := by
    rintro ⟨s, hs0, hst⟩
    apply max_le _ (idle_nonneg S n a t M)
    have h1 := sum_betaStar_eq_sub_idle hn ha hs0 (hst.trans hM)
    have h2 : (n : ℝ) * ∑ ℓ, betaStar S n a s ℓ ≤ ∑ ℓ, arrivals n a s ℓ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ => by linarith [betaStar_nonneg hn ha s ℓ]
    have h3 : -ψ s = s - (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a s ℓ := by simp only [hψ]; ring
    have h4 : ∑ ℓ, betaStar S n a s ℓ ≤ (n : ℝ)⁻¹ * ∑ ℓ, arrivals n a s ℓ := by
      rw [le_inv_mul_iff₀ hn']; exact h2
    have h5 := idle_mono S n a hst M
    simp only at h3 ⊢
    linarith
  apply le_antisymm
  · -- idle time ≤ Γ₂
    classical
    set P := (Finset.range M).filter (fun m => 0 < clip t (fr S n a m) (τ S n a m)) with hP
    by_cases hPe : P = ∅
    · have : idle S n a t M = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hm' : m ∉ P := by rw [hPe]; simp
        rw [hP, Finset.mem_filter] at hm'
        push Not at hm'
        exact le_antisymm (hm' hm) (clip_nonneg (fr_le_τ S n a m))
      rw [this]
      exact (le_max_right _ _).trans (le_ciSup hbdd ⟨0, le_refl _, ht⟩)
    · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.2 hPe
      set j := P.max' hPne with hj
      have hjP : j ∈ P := Finset.max'_mem P hPne
      rw [hP, Finset.mem_filter, Finset.mem_range] at hjP
      obtain ⟨hjM, hjpos⟩ := hjP
      have hafter : ∀ m ∈ Finset.range M, j < m → clip t (fr S n a m) (τ S n a m) = 0 := by
        intro m hm hjm
        have hmP : m ∉ P := fun h => absurd (Finset.le_max' P m h) (not_le.2 hjm)
        rw [hP, Finset.mem_filter] at hmP
        push Not at hmP
        exact le_antisymm (hmP hm) (clip_nonneg (fr_le_τ S n a m))
      set e := min (τ S n a j) t with he
      have hfre : fr S n a j < e := by
        unfold clip at hjpos
        rcases le_or_gt t (fr S n a j) with h | h
        · rw [min_eq_right h, min_eq_right (h.trans (fr_le_τ S n a j))] at hjpos; simp at hjpos
        · rw [min_eq_left h.le] at hjpos
          exact lt_min (by linarith [min_le_left (τ S n a j) t]) h
      -- key: for `s ∈ [fr j, e)`, `idle t = -ψ s + (e - s)`
      have hkey : ∀ s, fr S n a j ≤ s → s < e → idle S n a t M = -ψ s + (e - s) := by
        intro s hs1 hs2
        have hsτ : s < τ S n a j := hs2.trans_le (min_le_left _ _)
        have hst : s < t := hs2.trans_le (min_le_right _ _)
        have hs0 : 0 ≤ s := (fr_nonneg hn ha j).trans hs1
        have hbefore : ∀ m < j, fr S n a (m + 1) ≤ s := fun m hm =>
          (fr_mono hn ha (Nat.succ_le_of_lt hm)).trans hs1
        -- (i)
        have hi : idle S n a t M - idle S n a s M = e - s := by
          unfold idle
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · unfold clip
            rw [min_eq_right hsτ.le, min_eq_left hs1, min_eq_left (le_of_lt (hfre.trans_le
              (min_le_right _ _))), ← he]
            ring
          · intro m hm hmj
            rcases lt_or_gt_of_ne hmj with h | h
            · have h1 := hbefore m h
              have h2 := τ_le_fr_succ hn ha m
              have h3 := fr_le_τ S n a m
              unfold clip
              rw [min_eq_left (by linarith : τ S n a m ≤ t), min_eq_left (by linarith : fr S n a m ≤ t),
                min_eq_left (by linarith : τ S n a m ≤ s), min_eq_left (by linarith : fr S n a m ≤ s)]
              ring
            · have h1 := hafter m hm h
              have h2 := clip_mono (fr_le_τ S n a m) hst.le (t := t)
              have h3 := clip_nonneg (fr_le_τ S n a m) (t := s)
              rw [h1] at h2 ⊢
              linarith
          · intro h; exact absurd (Finset.mem_range.2 hjM) h
        -- (ii)
        have hii : idle S n a s M = -ψ s := by
          have h1 := sum_betaStar_eq_sub_idle hn ha hs0 (hst.le.trans hM)
          have h2 : ∑ ℓ, betaStar S n a s ℓ = ∑ m ∈ Finset.range j, (fr S n a (m + 1) - τ S n a m) := by
            rw [sum_betaStar hn ha hsτ.le]
            apply Finset.sum_congr rfl
            intro m hm
            have h3 := hbefore m (Finset.mem_range.1 hm)
            have h4 := τ_le_fr_succ hn ha m
            unfold clip
            rw [min_eq_left h3, min_eq_left (h4.trans h3)]
          have h3 : (n : ℝ) * ∑ m ∈ Finset.range j, (fr S n a (m + 1) - τ S n a m) =
              ∑ ℓ, ∑ i ∈ Finset.range (nx S n a j ℓ - 1), (a i).2 ℓ := by
            rw [Finset.mul_sum]
            simp_rw [work_eq (S := S) (a := a) hn]
            rw [← Finset.sum_fiberwise (Finset.range j) (fun m => ch S n a m)]
            apply Finset.sum_congr rfl
            intro ℓ _
            rw [← served_sum]
            apply Finset.sum_congr rfl
            intro m hm
            rw [(Finset.mem_filter.1 hm).2]
          have h4 : ∀ ℓ, nx S n a j ℓ - 1 = ⌊(n : ℝ) * s⌋₊ := by
            intro ℓ
            apply le_antisymm
            · exact nx_sub_one_le_floor hn ha (fun m hm =>
                (τ_le_fr_succ hn ha m).trans (hbefore m hm)) ℓ
            · have h5 := lt_nx_of_lt_τ S n a j hs1 hsτ ℓ
              rw [lt_div_iff₀ hn', mul_comm] at h5
              have := (Nat.floor_lt (by positivity)).2 h5
              omega
          have h5 : ∑ ℓ, arrivals n a s ℓ = ∑ ℓ, ∑ i ∈ Finset.range (nx S n a j ℓ - 1), (a i).2 ℓ := by
            apply Finset.sum_congr rfl
            intro ℓ _
            rw [h4 ℓ]; rfl
          rw [← h5, ← h2] at h3
          simp only [hψ]
          rw [← h3]
          field_simp
          linarith
        linarith
      apply le_of_forall_pos_lt_add
      intro ε hε
      set s := max (fr S n a j) (e - ε / 2) with hs
      have hs1 : fr S n a j ≤ s := le_max_left _ _
      have hs2 : s < e := max_lt hfre (by linarith)
      have hs3 : e - s ≤ ε / 2 := by have := le_max_right (fr S n a j) (e - ε / 2); linarith
      have hsmem : s ∈ Set.Icc (0 : ℝ) t :=
        ⟨(fr_nonneg hn ha j).trans hs1, hs2.le.trans (min_le_right _ _)⟩
      have hsup : -ψ s ≤ skorokhodΓ₂ ψ t :=
        (le_max_left _ _).trans (le_ciSup hbdd ⟨s, hsmem⟩)
      rw [hkey s hs1 hs2]
      linarith
  · exact ciSup_le hval


/-! ### Causality -/

lemma step_congr {a a' : ControlPath L} (σ : PriorityState L)
    (h : jobSize a (σ.next (σ.chosen S n)) (σ.chosen S n) =
      jobSize a' (σ.next (σ.chosen S n)) (σ.chosen S n)) :
    σ.step S n a = σ.step S n a' := by
  unfold PriorityState.step; rw [h]

lemma state_eq (hn : 1 ≤ n) {a a' : ControlPath L} {K : ℕ} (hK : ∀ i < K, a i = a' i) :
    ∀ m, (∀ j < m, τ S n a j < ((K : ℝ) + 1) / n) → priorityState S n a m = priorityState S n a' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have e := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    show (priorityState S n a m).step S n a = (priorityState S n a' m).step S n a'
    rw [← e]
    apply step_congr
    have h1 := chosen_le_τ S n a m
    have h2 := h m (Nat.lt_succ_self m)
    have hk := nx_pos (S := S) (n := n) (a := a) m (ch S n a m)
    have h3 : (nx S n a m (ch S n a m) : ℝ) < K + 1 := by
      have := h1.trans_lt h2
      rwa [div_lt_div_iff_of_pos_right (npos hn)] at this
    have h4 : nx S n a m (ch S n a m) - 1 < K := by
      have : nx S n a m (ch S n a m) < K + 1 := by exact_mod_cast h3
      omega
    unfold jobSize
    rw [hK _ h4]

theorem betaStar_causal (hn : 1 ≤ n) {a a' : ControlPath L} (ha : a ∈ pathSpace S n)
    (ha' : a' ∈ pathSpace S n) (K : ℕ) (hK : ∀ i < K, a i = a' i) (t : ℝ) (_ht : 0 ≤ t)
    (htK : t < ((K : ℝ) + 1) / n) : betaStar S n a t = betaStar S n a' t := by
  obtain ⟨M, hM, hM'⟩ := exists_first hn ha t
  have hst : ∀ m ≤ M, priorityState S n a m = priorityState S n a' m := fun m hm =>
    state_eq hn hK m (fun j hj => (hM' j (lt_of_lt_of_le hj hm)).trans_lt htK)
  have hτ : ∀ m ≤ M, τ S n a m = τ S n a' m := fun m hm => by simp only [τ, hst m hm]
  have hch : ∀ m ≤ M, ch S n a m = ch S n a' m := fun m hm => by simp only [ch, hst m hm]
  have hfr : ∀ m ≤ M, fr S n a m = fr S n a' m := fun m hm => by simp only [fr, hst m hm]
  have hM2 : t ≤ τ S n a' M := (hτ M le_rfl) ▸ hM
  funext ℓ
  rw [betaStar_eq_sum hn ha hM, betaStar_eq_sum hn ha' hM2]
  have hfil : (Finset.range M).filter (fun m => ch S n a m = ℓ) =
      (Finset.range M).filter (fun m => ch S n a' m = ℓ) := by
    apply Finset.filter_congr
    intro m hm
    rw [hch m (Finset.mem_range.1 hm).le]
  rw [hfil]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)
  rw [hτ m hm'.le, hfr (m + 1) hm']


/-! ### Measurability -/

lemma max'_eq_iff {α : Type*} [LinearOrder α] (s : Finset α) (h : s.Nonempty) (x : α) :
    s.max' h = x ↔ x ∈ s ∧ ∀ y ∈ s, y ≤ x := by
  constructor
  · rintro rfl; exact ⟨Finset.max'_mem s h, fun y hy => Finset.le_max' s y hy⟩
  · rintro ⟨hx, hy⟩; exact le_antisymm (Finset.max'_le s h x hy) (Finset.le_max' s x hx)

lemma measurable_τ' (m : ℕ) (hfr : Measurable (fun a : ControlPath L => fr S n a m))
    (hnx : ∀ ℓ, Measurable (fun a : ControlPath L => nx S n a m ℓ)) :
    Measurable (fun a : ControlPath L => τ S n a m) := by
  have hg : Measurable (fun N : Fin L → ℕ =>
      Finset.univ.inf' ⟨S.first, Finset.mem_univ _⟩ (fun ℓ => (N ℓ : ℝ) / n)) :=
    measurable_of_countable _
  exact hfr.max (hg.comp (measurable_pi_iff.2 hnx))

lemma measurable_ch' (m : ℕ) (hτ : Measurable (fun a : ControlPath L => τ S n a m))
    (hnx : ∀ ℓ, Measurable (fun a : ControlPath L => nx S n a m ℓ)) :
    Measurable (fun a : ControlPath L => ch S n a m) := by
  have hP : ∀ ℓ, MeasurableSet {a : ControlPath L | (nx S n a m ℓ : ℝ) / n ≤ τ S n a m} :=
    fun ℓ => measurableSet_le ((Measurable.of_discrete.comp (hnx ℓ)).div_const _) hτ
  apply measurable_to_countable'
  intro ℓ0
  have e : (fun a : ControlPath L => ch S n a m) ⁻¹' {ℓ0} =
      {a | (nx S n a m ℓ0 : ℝ) / n ≤ τ S n a m} ∩
        ⋂ ℓ, ({a | (nx S n a m ℓ : ℝ) / n ≤ τ S n a m}ᶜ ∪ {_a | ℓ ≤ ℓ0}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [ch, PriorityState.chosen, max'_eq_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ℓ => (em _).elim (fun h => Or.inr (h2 ℓ h)) Or.inl⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ℓ hℓ => (h2 ℓ).resolve_left (not_not.2 hℓ)⟩
  rw [e]
  exact (hP ℓ0).inter (MeasurableSet.iInter fun ℓ => (hP ℓ).compl.union (MeasurableSet.const _))

variable (S n) in
lemma measurable_state (m : ℕ) :
    Measurable (fun a : ControlPath L => fr S n a m) ∧
      ∀ ℓ, Measurable (fun a : ControlPath L => nx S n a m ℓ) := by
  induction m with
  | zero => exact ⟨measurable_const, fun ℓ => measurable_const⟩
  | succ m ih =>
    obtain ⟨hfr, hnx⟩ := ih
    have hvec : Measurable (fun a : ControlPath L => (priorityState S n a m).next) :=
      measurable_pi_iff.2 hnx
    have hτ := measurable_τ' m hfr hnx
    have hch := measurable_ch' m hτ hnx
    refine ⟨?_, fun ℓ => ?_⟩
    · show Measurable (fun a : ControlPath L => τ S n a m +
        jobSize a (nx S n a m (ch S n a m)) (ch S n a m) / n)
      refine hτ.add (Measurable.div_const ?_ _)
      have hF : Measurable (fun p : ControlPath L × (ℕ × Fin L) => jobSize p.1 p.2.1 p.2.2) := by
        apply measurable_from_prod_countable_left
        intro y
        unfold jobSize
        exact (measurable_pi_apply y.2).comp (measurable_snd.comp (measurable_pi_apply (y.1 - 1)))
      have hidx : Measurable (fun a : ControlPath L => (nx S n a m (ch S n a m), ch S n a m)) := by
        refine Measurable.prodMk ?_ hch
        have : Measurable (fun p : (Fin L → ℕ) × Fin L => p.1 p.2) := measurable_of_countable _
        exact this.comp (hvec.prodMk hch)
      exact hF.comp (measurable_id.prodMk hidx)
    · show Measurable (fun a : ControlPath L => Function.update (priorityState S n a m).next
        (ch S n a m) ((priorityState S n a m).next (ch S n a m) + 1) ℓ)
      simp_rw [Function.update_apply]
      refine Measurable.ite ?_ ?_ (hnx ℓ)
      · have := hch (measurableSet_singleton ℓ)
        convert this using 1
        ext a; simp [eq_comm]
      · have : Measurable (fun p : (Fin L → ℕ) × Fin L => p.1 p.2 + 1) := measurable_of_countable _
        exact this.comp (hvec.prodMk hch)

variable (S n) in
lemma measurable_τ (m : ℕ) : Measurable (fun a : ControlPath L => τ S n a m) :=
  measurable_τ' m (measurable_state S n m).1 (measurable_state S n m).2

variable (S n) in
lemma measurable_ch (m : ℕ) : Measurable (fun a : ControlPath L => ch S n a m) :=
  measurable_ch' m (measurable_τ S n m) (measurable_state S n m).2

theorem betaStar_measurable : Measurable (betaStar S n) := by
  rw [measurable_pi_iff]; intro t
  rw [measurable_pi_iff]; intro ℓ
  set E : Set (ControlPath L × ℝ) := {p | p.2 ∈ Set.Icc 0 t} ∩
    ⋃ m, ({p | ch S n p.1 m = ℓ} ∩ {p | τ S n p.1 m ≤ p.2} ∩ {p | p.2 < fr S n p.1 (m + 1)}) with hE
  have hEm : MeasurableSet E := by
    refine (measurable_snd measurableSet_Icc).inter (MeasurableSet.iUnion fun m => ?_)
    refine (((measurable_ch S n m).comp measurable_fst (measurableSet_singleton ℓ)).inter
      (measurableSet_le ((measurable_τ S n m).comp measurable_fst) measurable_snd)).inter
      (measurableSet_lt measurable_snd ((measurable_state S n (m + 1)).1.comp measurable_fst))
  have := (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hEm).ennreal_toReal
  convert this using 1
  funext a
  unfold betaStar
  congr 2
  ext s
  simp only [hE, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
    serviceInterval_eq, Set.mem_Ico, exists_prop, and_assoc]


end PrioCore

end HighUncertHT.Game

open HighUncertHT.Game HighUncertHT.Game.PrioCore in
theorem solution {L : ℕ} (S : Setting L) (n : ℕ) (hn : 1 ≤ n) :
    betaStar S n ∈ admissibleStrategies S n := by
  refine ⟨betaStar_measurable, fun a ha => betaStar_lipSim hn ha,
    fun a ha t _ ℓ => betaStar_nonneg hn ha t ℓ, fun a ha t ht => betaStar_workConserving hn ha ht,
    fun a ha a' ha' K hK t ht htK => betaStar_causal hn ha ha' K hK t ht htK⟩
