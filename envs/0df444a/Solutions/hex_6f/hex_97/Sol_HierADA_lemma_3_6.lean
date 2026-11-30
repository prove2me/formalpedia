-- Prove2me | solution 1 for HierADA.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:02:21.866134+00:00
-- url     : https://prove2.me/submissions/500aaf89-0dc8-4006-a2dd-ea26d6caa06b

import Mathlib
import Definitions.hex_f3.hex_66.Def_IsRandomnessNecessaryADA_Plain_Protocol
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_43.hex_13.Def_HierADA_objective
import Definitions.hex_c3.hex_7f.Def_HierADA_regWeights

set_option autoImplicit false

open IsRandomnessNecessaryADA.Plain Finset

namespace L336

/-- The clipped weights `(1/r) clip_{[0,8]}((τ/4) G_i + c)`. -/
noncomputable def cw (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) : Fin r → ℝ :=
  fun i => 1 / (r : ℝ) * min 8 (max 0 (τ / 4 * G i + c))

lemma cw_nonneg (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) (i : Fin r) : 0 ≤ cw τ r G c i := by
  unfold cw
  apply mul_nonneg (by positivity)
  exact le_min (by norm_num) (le_max_left _ _)

lemma cw_le (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) (i : Fin r) : cw τ r G c i ≤ 8 / r := by
  unfold cw
  rw [show (8 : ℝ) / r = 1 / r * 8 by ring]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

lemma cw_mono (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) {c c' : ℝ} (h : c ≤ c') (i : Fin r) :
    cw τ r G c i ≤ cw τ r G c' i := by
  unfold cw
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact min_le_min_left _ (max_le_max_left _ (by linarith))

lemma exists_c (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) : ∃ c, ∑ i, cw τ r G c i = 1 := by
  set M : ℝ := ∑ i, |τ / 4 * G i| + 8 with hM
  have hbd : ∀ i, |τ / 4 * G i| ≤ ∑ i, |τ / 4 * G i| := fun i =>
    single_le_sum (f := fun i => |τ / 4 * G i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hcont : Continuous fun c => ∑ i, cw τ r G c i := by
    unfold cw
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.min (continuous_const.max
        (continuous_const.add continuous_id)))
  have h0 : ∑ i, cw τ r G (-M) i = 0 := by
    apply sum_eq_zero; intro i _
    unfold cw
    have : τ / 4 * G i + -M ≤ 0 := by
      have := neg_abs_le (τ / 4 * G i); have := le_abs_self (τ / 4 * G i)
      have := hbd i; rw [hM]; linarith
    rw [max_eq_left this, min_eq_right (by norm_num)]; ring
  have h8 : ∑ i, cw τ r G M i = 8 := by
    have : ∀ i, cw τ r G M i = 8 / r := by
      intro i; unfold cw
      have : 8 ≤ τ / 4 * G i + M := by
        have := neg_abs_le (τ / 4 * G i); have := hbd i; rw [hM]; linarith
      rw [max_eq_right (by linarith), min_eq_left this]; ring
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hle : -M ≤ M := by
    have : 0 ≤ ∑ i, |τ / 4 * G i| := sum_nonneg fun _ _ => abs_nonneg _
    rw [hM]; linarith
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (∑ i, cw τ r G (-M) i) (∑ i, cw τ r G M i) by
      rw [h0, h8]; constructor <;> norm_num)
  exact ⟨c, hc⟩

lemma cw_mem (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) (hsum : ∑ i, cw τ r G c i = 1) :
    cw τ r G c ∈ NondualOpt.cappedSimplex r 8 :=
  ⟨fun i => ⟨cw_nonneg τ r G c i, cw_le τ r G c i⟩, hsum⟩

/-- Strong concavity at the clipped weights. -/
lemma strong (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) (c : ℝ)
    (hsum : ∑ i, cw τ r G c i = 1) (v : Fin r → ℝ) (hv : v ∈ NondualOpt.cappedSimplex r 8) :
    HierADA.objective τ r G v + (r : ℝ) / 2 * ∑ i, (v i - cw τ r G c i) ^ 2 ≤
      HierADA.objective τ r G (cw τ r G c) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set w := cw τ r G c with hw
  have hid : HierADA.objective τ r G w - HierADA.objective τ r G v -
      (r : ℝ) / 2 * ∑ i, (v i - w i) ^ 2 =
      ∑ i, -((τ / 4 * G i - r * w i + 1) * (v i - w i)) := by
    unfold HierADA.objective HierADA.penalty
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    field_simp
    ring
  have hterm : ∀ i, (τ / 4 * G i - r * w i + 1) * (v i - w i) ≤ (1 - c) * (v i - w i) := by
    intro i
    have hrw : (r : ℝ) * w i = min 8 (max 0 (τ / 4 * G i + c)) := by
      rw [hw]; unfold cw; field_simp
    rw [hrw]
    have hv0 := (hv.1 i).1; have hv8 := (hv.1 i).2
    have hw0 := cw_nonneg τ r G c i; have hw8 := cw_le τ r G c i
    rw [← hw] at hw0 hw8
    set a := τ / 4 * G i + c with ha
    have : τ / 4 * G i - min 8 (max 0 a) + 1 = (a - min 8 (max 0 a)) + (1 - c) := by rw [ha]; ring
    rw [this, add_mul]
    suffices (a - min 8 (max 0 a)) * (v i - w i) ≤ 0 by linarith
    rcases le_or_gt a 0 with h | h
    · have hm : min 8 (max 0 a) = 0 := by rw [max_eq_left h]; norm_num
      have hwi : w i = 0 := by
        have : (r : ℝ) * w i = 0 := by rw [hrw, hm]
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · exact h'
      rw [hm, hwi]; nlinarith
    rcases le_or_gt a 8 with h' | h'
    · rw [max_eq_right h.le, min_eq_right h']; simp
    · have hm : min 8 (max 0 a) = 8 := by rw [max_eq_right h.le, min_eq_left h'.le]
      have hwi : w i = 8 / r := by
        have : (r : ℝ) * w i = 8 := by rw [hrw, hm]
        field_simp; linarith
      rw [hm, hwi]
      have : v i - 8 / r ≤ 0 := by linarith
      nlinarith
  have hsumv : ∑ i, v i = 1 := hv.2
  have h2 : ∑ i, -((τ / 4 * G i - r * w i + 1) * (v i - w i)) ≥ 0 := by
    have : ∑ i, (τ / 4 * G i - r * w i + 1) * (v i - w i) ≤ ∑ i, (1 - c) * (v i - w i) :=
      sum_le_sum fun i _ => hterm i
    rw [← mul_sum, sum_sub_distrib, hsumv, hsum] at this
    rw [sum_neg_distrib]; linarith
  linarith

lemma maxim (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) (c : ℝ)
    (hsum : ∑ i, cw τ r G c i = 1) (v : Fin r → ℝ) (hv : v ∈ NondualOpt.cappedSimplex r 8) :
    HierADA.objective τ r G v ≤ HierADA.objective τ r G (cw τ r G c) := by
  have := strong τ r hr G c hsum v hv
  have : 0 ≤ (r : ℝ) / 2 * ∑ i, (v i - cw τ r G c i) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith

lemma regW_eq (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) (c : ℝ)
    (hsum : ∑ i, cw τ r G c i = 1) : HierADA.regWeights τ r G = cw τ r G c := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hex : ∃ w, w ∈ NondualOpt.cappedSimplex r 8 ∧ ∀ v ∈ NondualOpt.cappedSimplex r 8,
      HierADA.objective τ r G v ≤ HierADA.objective τ r G w :=
    ⟨cw τ r G c, cw_mem τ r G c hsum, maxim τ r hr G c hsum⟩
  have hspec := Classical.epsilon_spec hex
  have hW : HierADA.regWeights τ r G ∈ NondualOpt.cappedSimplex r 8 := hspec.1
  have hge : HierADA.objective τ r G (cw τ r G c) ≤
      HierADA.objective τ r G (HierADA.regWeights τ r G) := hspec.2 _ (cw_mem τ r G c hsum)
  have hs := strong τ r hr G c hsum _ hW
  have hz : ∑ i, (HierADA.regWeights τ r G i - cw τ r G c i) ^ 2 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 < (r : ℝ) / 2 * ∑ i, (HierADA.regWeights τ r G i - cw τ r G c i) ^ 2 :=
      mul_pos (by positivity) hcon
    linarith
  funext i
  have h0 : ∑ i, (HierADA.regWeights τ r G i - cw τ r G c i) ^ 2 = 0 :=
    le_antisymm hz (sum_nonneg fun _ _ => sq_nonneg _)
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
    (HierADA.regWeights τ r G i - cw τ r G c i))).mp h0 i (mem_univ i)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

lemma erase_bound (τ : ℝ) (r : ℕ) (G G' : Fin r → ℝ) (c c' : ℝ) (i0 : Fin r)
    (hG : ∀ l, l ≠ i0 → G l = G' l) (hs : ∑ i, cw τ r G c i = 1) (hs' : ∑ i, cw τ r G' c' i = 1) :
    ∑ l ∈ univ.erase i0, |cw τ r G c l - cw τ r G' c' l| ≤ 8 / r := by
  have hsame : ∀ l ∈ univ.erase i0, cw τ r G' c' l = cw τ r G c' l := by
    intro l hl; unfold cw; rw [hG l (ne_of_mem_erase hl)]
  rcases le_total c c' with h | h
  · have : ∀ l ∈ univ.erase i0, |cw τ r G c l - cw τ r G' c' l| = cw τ r G' c' l - cw τ r G c l := by
      intro l hl; rw [hsame l hl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cw_mono τ r G h l))]
    rw [sum_congr rfl this, sum_sub_distrib, sum_erase_eq_sub (mem_univ _),
      sum_erase_eq_sub (mem_univ _), hs, hs']
    have := cw_le τ r G c i0; have := cw_nonneg τ r G' c' i0; linarith
  · have : ∀ l ∈ univ.erase i0, |cw τ r G c l - cw τ r G' c' l| = cw τ r G c l - cw τ r G' c' l := by
      intro l hl; rw [hsame l hl, abs_of_nonneg (sub_nonneg.mpr (cw_mono τ r G h l))]
    rw [sum_congr rfl this, sum_sub_distrib, sum_erase_eq_sub (mem_univ _),
      sum_erase_eq_sub (mem_univ _), hs, hs']
    have := cw_le τ r G' c' i0; have := cw_nonneg τ r G c i0; linarith

end L336

open L336 in
theorem solution (τ : ℝ) (hτ : 0 < τ) (r : ℕ) (hr : 1 ≤ r) :
    (∀ G : Fin r → ℝ, ∃ c : ℝ,
      ∑ i, 1 / (r : ℝ) * min 8 (max 0 (τ / 4 * G i + c)) = 1 ∧
      (fun i => 1 / (r : ℝ) * min 8 (max 0 (τ / 4 * G i + c))) ∈ NondualOpt.cappedSimplex r 8 ∧
      (∀ v ∈ NondualOpt.cappedSimplex r 8, HierADA.objective τ r G v ≤
        HierADA.objective τ r G fun i => 1 / (r : ℝ) * min 8 (max 0 (τ / 4 * G i + c))) ∧
      HierADA.regWeights τ r G = fun i => 1 / (r : ℝ) * min 8 (max 0 (τ / 4 * G i + c))) ∧
    ∀ {U : Type} (G : U → ℝ) (f : StatisticalQuery U) (s s' : Fin r → U),
      PrivLearn.Generic.Neighbors s s' →
        |∑ i, HierADA.regWeights τ r (fun i => G (s i)) i * (f (s i) : ℝ) -
            ∑ i, HierADA.regWeights τ r (fun i => G (s' i)) i * (f (s' i) : ℝ)| ≤ 16 / r := by
  refine ⟨fun G => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_c τ r hr G
    exact ⟨c, hc, cw_mem τ r G c hc, maxim τ r hr G c hc, regW_eq τ r hr G c hc⟩
  · intro U G f s s' hn
    obtain ⟨i0, -, hrest⟩ := hn
    obtain ⟨c, hc⟩ := exists_c τ r hr (fun i => G (s i))
    obtain ⟨c', hc'⟩ := exists_c τ r hr (fun i => G (s' i))
    rw [regW_eq τ r hr _ c hc, regW_eq τ r hr _ c' hc']
    set w := cw τ r (fun i => G (s i)) c
    set w' := cw τ r (fun i => G (s' i)) c'
    have hE := erase_bound τ r (fun i => G (s i)) (fun i => G (s' i)) c c' i0
      (fun l hl => by simp only [hrest l hl]) hc hc'
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← add_sum_erase _ _ (mem_univ i0)]
    have h1 : |w i0 * (f (s i0) : ℝ) - w' i0 * (f (s' i0) : ℝ)| ≤ 8 / r := by
      have a0 := cw_nonneg τ r (fun i => G (s i)) c i0
      have a8 := cw_le τ r (fun i => G (s i)) c i0
      have b0 := cw_nonneg τ r (fun i => G (s' i)) c' i0
      have b8 := cw_le τ r (fun i => G (s' i)) c' i0
      have f0 := (f (s i0)).2.1; have f1 := (f (s i0)).2.2
      have g0 := (f (s' i0)).2.1; have g1 := (f (s' i0)).2.2
      rw [abs_le]; constructor <;> nlinarith
    have h2 : ∑ l ∈ univ.erase i0, |w l * (f (s l) : ℝ) - w' l * (f (s' l) : ℝ)| ≤
        ∑ l ∈ univ.erase i0, |w l - w' l| := by
      apply sum_le_sum; intro l hl
      rw [hrest l (ne_of_mem_erase hl), ← sub_mul, abs_mul]
      have f0 := (f (s' l)).2.1; have f1 := (f (s' l)).2.2
      rw [abs_of_nonneg f0]
      exact mul_le_of_le_one_right (abs_nonneg _) f1
    have : (16 : ℝ) / r = 8 / r + 8 / r := by ring
    linarith
