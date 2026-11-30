-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_epoch_expected_play
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:30:59.756258+00:00
-- url     : https://prove2.me/submissions/7d160506-478e-4983-96aa-517a5193ae0f

import Theorems.hex_7a.hex_1f.Thm_MinimaxAltRegret_Main_bernoulli_product_weights
import Theorems.hex_46.hex_6f.Thm_MinimaxAltRegret_Main_disk_round_expectation
import Theorems.hex_08.hex_85.Thm_MinimaxAltRegret_Main_disk_epoch_structure

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace E2Play
open MinimaxAltRegret.Main

lemma delta_pos (k : ℕ) : 0 < diskDelta k := by
  unfold diskDelta diskScale; positivity

lemma start_mono {a b : ℕ} (h : a ≤ b) : diskStart a ≤ diskStart b := by
  unfold diskStart
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

lemma epochOf_le (t : ℕ) : diskStart (diskEpochOf t) ≤ t := by
  unfold diskEpochOf
  exact Nat.findGreatest_spec (P := fun k => diskStart k ≤ t) (Nat.zero_le t)
    (by simp [diskStart])

lemma dir_norm (φ : ℝ) : ‖diskDir φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [diskDir, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma inner_bound (φ : ℝ) (x : Point 2) (hx : x ∈ unitDisk) :
    |inner ℝ (diskDir φ) x| ≤ 1 := by
  have h1 := abs_real_inner_le_norm (diskDir φ) x
  have h2 : ‖x‖ ≤ 1 := hx
  rw [dir_norm] at h1
  linarith

lemma H1_cont (φ : ℝ) : Continuous (diskH1 φ) := by
  unfold diskH1; fun_prop

lemma H2_cont (φ δ : ℝ) : Continuous (diskH2 φ δ) := by
  unfold diskH2; fun_prop

lemma H1_range (φ : ℝ) (x : Point 2) (hx : x ∈ unitDisk) :
    0 ≤ diskH1 φ x ∧ diskH1 φ x ≤ 1 := by
  have := abs_le.mp (inner_bound φ x hx)
  unfold diskH1; constructor <;> linarith [this.1, this.2]

lemma H2_range (φ δ : ℝ) (hδ : 0 < δ) (x : Point 2) (hx : x ∈ unitDisk) :
    0 ≤ diskH2 φ δ x ∧ diskH2 φ δ x ≤ 1 := by
  have := abs_le.mp (inner_bound φ x hx)
  unfold diskH2
  have hq : 0 ≤ (1 - inner ℝ (diskDir φ) x) / δ := div_nonneg (by linarith) hδ.le
  constructor
  · have := le_max_right (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0; linarith
  · have : max (1 - (1 - inner ℝ (diskDir φ) x) / δ) 0 ≤ 1 := max_le (by linarith) zero_le_one
    linarith

lemma loss_cont (J : ℕ) (β : ℕ → Bool) (t : ℕ) : Continuous (diskLoss J β t) := by
  unfold diskLoss
  split_ifs
  · exact H2_cont _ _
  · exact H1_cont _
  · exact continuous_const

lemma loss_range (J : ℕ) (β : ℕ → Bool) (t : ℕ) (x : Point 2) (hx : x ∈ unitDisk) :
    0 ≤ diskLoss J β t x ∧ diskLoss J β t x ≤ 1 := by
  unfold diskLoss
  split_ifs
  · exact H2_range _ _ (delta_pos _) x hx
  · exact H1_range _ x hx
  · simp

lemma phase_congr (β β' : ℕ → Bool) (k : ℕ) (h : ∀ t < diskStart k, β t = β' t) :
    diskPhase β k = diskPhase β' k := by
  unfold diskPhase
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
  have hs := start_mono hmk
  rw [(disk_epoch_structure).1 m] at hs
  have hiff : diskHit β m ↔ diskHit β' m := by
    constructor
    · rintro ⟨i, hi, hb⟩
      refine ⟨i, hi, ?_⟩
      have : diskStart m + i < diskStart k := by
        have := Finset.mem_range.mp hi; omega
      rw [← h _ this]; exact hb
    · rintro ⟨i, hi, hb⟩
      refine ⟨i, hi, ?_⟩
      have : diskStart m + i < diskStart k := by
        have := Finset.mem_range.mp hi; omega
      rw [h _ this]; exact hb
  by_cases h1 : diskHit β m
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]

lemma loss_congr (J : ℕ) (β β' : ℕ → Bool) (s : ℕ) (h : ∀ t < s, β t = β' t) :
    ∀ t < s, diskLoss J β t = diskLoss J β' t := by
  intro t ht
  have hp : diskPhase β (diskEpochOf t) = diskPhase β' (diskEpochOf t) :=
    phase_congr β β' _ (fun u hu => h u (by have := epochOf_le t; omega))
  unfold diskLoss
  rw [hp, h t ht]

lemma bits_update (T : ℕ) (b : Fin T → Bool) (s : ℕ) (hs : s < T) (c : Bool) :
    diskBits T (Function.update b ⟨s, hs⟩ c) = Function.update (diskBits T b) s c := by
  funext t
  unfold diskBits
  by_cases ht : t < T
  · rw [dif_pos ht]
    by_cases hts : t = s
    · subst hts; simp
    · rw [Function.update_of_ne (by intro h; exact hts (congrArg Fin.val h)),
        Function.update_of_ne hts, dif_pos ht]
  · rw [dif_neg ht, Function.update_of_ne (by omega), dif_neg ht]

end E2Play

open MinimaxAltRegret.Main E2Play in
theorem solution (T J : ℕ) (hJ : diskStart J ≤ T) (k : ℕ) (hk : k < J)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (learner : HistoryLearner unitDisk (Point 2 → ℝ) Ω) :
    (diskLen k : ℝ) * diskProb k / 2 ≤
      ∑ b : Fin T → Bool, diskWeight J T b *
        ∫ ω, diskEpochPlay J (diskBits T b) k
          (fun t => (response learner (diskLoss J (diskBits T b)) t ω).val) ∂μ := by
  obtain ⟨hst, hep, -⟩ := disk_epoch_structure
  -- notation
  let xs : (Fin T → Bool) → ℕ → Ω → Point 2 := fun b t ω =>
    (response learner (diskLoss J (diskBits T b)) t ω).val
  have hxs_mem : ∀ b t ω, xs b t ω ∈ unitDisk := fun b t ω =>
    (response learner (diskLoss J (diskBits T b)) t ω).2
  have hxs_meas : ∀ b t, Measurable (xs b t) := fun b t =>
    measurable_subtype_coe.comp (learner.measurable_choose t _)
  have hint : ∀ (g : Point 2 → ℝ), Continuous g → (∀ x ∈ unitDisk, 0 ≤ g x ∧ g x ≤ 1) →
      ∀ b t, Integrable (fun ω => g (xs b t ω)) μ := by
    intro g hg hr b t
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hg.measurable.comp (hxs_meas b t)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    have := hr _ (hxs_mem b t ω)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hintL : ∀ b s t, Integrable (fun ω => diskLoss J (diskBits T b) s (xs b t ω)) μ :=
    fun b s t => hint _ (loss_cont _ _ _) (fun x hx => loss_range _ _ _ x hx) b t
  -- weights
  have hπ : ∀ t : Fin T, 0 ≤ diskBitProb J t ∧ diskBitProb J t ≤ 1 := by
    intro t
    unfold diskBitProb
    split_ifs
    · have h := delta_pos (diskEpochOf t)
      unfold diskProb
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]; linarith
    · exact ⟨le_refl _, zero_le_one⟩
  obtain ⟨hw0, hw1, hw3⟩ := bernoulli_product_weights T (fun t => diskBitProb J t) hπ
  have hW : ∀ b, diskWeight J T b =
      ∏ t, (if b t then diskBitProb J t else 1 - diskBitProb J t) := fun b => rfl
  have hw0' : ∀ b, 0 ≤ diskWeight J T b := fun b => by rw [hW]; exact hw0 b
  have hw1' : ∑ b, diskWeight J T b = 1 := by simp only [hW]; exact hw1
  -- per-round bound for the first term
  have hround : ∀ i < diskLen k, diskProb k / 2 ≤
      ∑ b : Fin T → Bool, diskWeight J T b *
        ∫ ω, diskLoss J (diskBits T b) (diskStart k + i) (xs b (diskStart k + i) ω) ∂μ := by
    intro i hi
    set s := diskStart k + i with hs_def
    have hsJ : diskStart (k+1) ≤ diskStart J := start_mono hk
    have hsT : s < T := by rw [hst k] at hsJ; omega
    have hepoch : diskEpochOf s = k := hep k i hi.le
    have hact : diskEpochOf s < J ∧ s < diskStart (diskEpochOf s) + diskLen (diskEpochOf s) := by
      rw [hepoch]; exact ⟨hk, by omega⟩
    have hprob : diskBitProb J s = diskProb k := by
      unfold diskBitProb; rw [if_pos hact, hepoch]
    set G : (Fin T → Bool) → ℝ := fun b =>
      ∫ ω, diskLoss J (diskBits T b) s (xs b s ω) ∂μ with hG
    -- the effect of fixing bit s
    have hfix : ∀ b c, G (Function.update b ⟨s, hsT⟩ c) =
        ∫ ω, (if c then diskH2 (diskPhase (diskBits T b) k) (diskDelta k)
          else diskH1 (diskPhase (diskBits T b) k)) (xs b s ω) ∂μ := by
      intro b c
      have hbits := bits_update T b s hsT c
      have hagree : ∀ t < s, diskBits T (Function.update b ⟨s, hsT⟩ c) t = diskBits T b t := by
        intro t ht; rw [hbits, Function.update_of_ne (by omega)]
      have hloss := loss_congr J _ _ s hagree
      have hx : ∀ ω, xs (Function.update b ⟨s, hsT⟩ c) s ω = xs b s ω := by
        intro ω
        simp only [xs, response]
        congr 2
        funext i
        exact hloss i.val i.isLt
      have hphase : diskPhase (diskBits T (Function.update b ⟨s, hsT⟩ c)) k =
          diskPhase (diskBits T b) k :=
        phase_congr _ _ k (fun t ht => hagree t (by omega))
      have hcur : diskLoss J (diskBits T (Function.update b ⟨s, hsT⟩ c)) s =
          (if c then diskH2 (diskPhase (diskBits T b) k) (diskDelta k)
            else diskH1 (diskPhase (diskBits T b) k)) := by
        unfold diskLoss
        rw [if_pos hact, hepoch, hphase, hbits, Function.update_self]
      simp only [hG, hx, hcur]
    have h3 := hw3 ⟨s, hsT⟩ G
    simp only [← hW] at h3
    change _ ≤ ∑ b, diskWeight J T b * G b
    rw [h3]
    simp only [hprob, hfix, if_true, Bool.false_eq_true, if_false]
    have hpb : ∀ b, diskProb k / 2 ≤
        diskProb k * ∫ ω, diskH2 (diskPhase (diskBits T b) k) (diskDelta k) (xs b s ω) ∂μ +
        (1 - diskProb k) * ∫ ω, diskH1 (diskPhase (diskBits T b) k) (xs b s ω) ∂μ := by
      intro b
      set φ := diskPhase (diskBits T b) k
      have i2 := hint _ (H2_cont φ (diskDelta k))
        (fun x hx => H2_range φ _ (delta_pos k) x hx) b s
      have i1 := hint _ (H1_cont φ) (fun x hx => H1_range φ x hx) b s
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _)
        (i1.const_mul _)]
      have hc : diskProb k / 2 = ∫ _ω, diskProb k / 2 ∂μ := by simp
      rw [hc]
      refine integral_mono (integrable_const _) ((i2.const_mul _).add (i1.const_mul _))
        (fun ω => ?_)
      have := disk_round_expectation φ (diskDelta k) (delta_pos k) (xs b s ω) (hxs_mem b s ω)
      simpa [diskProb] using this
    calc diskProb k / 2 = ∑ b, diskWeight J T b * (diskProb k / 2) := by
          rw [← Finset.sum_mul, hw1', one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hpb b) (hw0' b))
  -- the second term is nonnegative
  have hsecond : ∀ i, 0 ≤ ∑ b : Fin T → Bool, diskWeight J T b *
        ∫ ω, diskLoss J (diskBits T b) (diskStart k + i) (xs b (diskStart k + i + 1) ω) ∂μ := by
    intro i
    refine Finset.sum_nonneg (fun b _ => mul_nonneg (hw0' b) (integral_nonneg (fun ω => ?_)))
    exact (loss_range _ _ _ _ (hxs_mem _ _ _)).1
  -- assemble
  have hexp : ∀ b, (∫ ω, diskEpochPlay J (diskBits T b) k (fun t => xs b t ω) ∂μ) =
      ∑ i ∈ Finset.range (diskLen k),
        ((∫ ω, diskLoss J (diskBits T b) (diskStart k + i) (xs b (diskStart k + i) ω) ∂μ) +
         ∫ ω, diskLoss J (diskBits T b) (diskStart k + i) (xs b (diskStart k + i + 1) ω) ∂μ) := by
    intro b
    unfold diskEpochPlay
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      exact integral_add (hintL _ _ _) (hintL _ _ _)
    · intro i _; exact (hintL _ _ _).add (hintL _ _ _)
  change (diskLen k : ℝ) * diskProb k / 2 ≤
      ∑ b : Fin T → Bool, diskWeight J T b *
        ∫ ω, diskEpochPlay J (diskBits T b) k (fun t => xs b t ω) ∂μ
  simp only [hexp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin T → Bool)))]
  rw [← Finset.sum_add_distrib]
  calc (diskLen k : ℝ) * diskProb k / 2 = ∑ i ∈ Finset.range (diskLen k), (diskProb k / 2 + 0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
        add_le_add (hround i (Finset.mem_range.mp hi)) (hsecond i))
