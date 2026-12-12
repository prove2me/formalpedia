-- Prove2me | solution 1 for QApproxCount.Counting.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:45:22.977017+00:00
-- url     : https://prove2.me/submissions/c74642f7-39e2-4752-b05f-097129d45947

import Mathlib
import Definitions.hex_d5.hex_16.Def_QApproxCount_Counting_Algorithm
import Theorems.hex_90.hex_2a.Thm_QApproxCount_Counting_eq_1
import Theorems.hex_5d.hex_66.Thm_QApproxCount_Counting_eqs_2_6
import Theorems.hex_50.hex_f0.Thm_QApproxCount_Counting_eqs_7_12
import Theorems.hex_1b.hex_92.Thm_QApproxCount_Counting_eqs_15_28
import Theorems.hex_3f.hex_41.Thm_QApproxCount_Counting_eqs_30_32
import Theorems.hex_4d.hex_bb.Thm_QApproxCount_Counting_lemma_2
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open QApproxCount.Counting
open scoped ENNReal
namespace CountingProof

variable {α β : Type}
lemma prob_le_one (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self' (fun _ _ => zero_le) _

lemma bad_bind (p : PMF α) (f : α → PMF β) (bad : Set β)
    (E : Set α) {a b : ℝ≥0∞} (ha : p.toOuterMeasure E ≤ a)
    (hb : ∀ x, x ∉ E → (f x).toOuterMeasure bad ≤ b) :
    (p.bind f).toOuterMeasure bad ≤ a + b := by
  classical
  rw [PMF.toOuterMeasure_bind_apply]
  apply le_trans _ (add_le_add_left ha b)
  rw [PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' x, (E.indicator p x + p x * b) := by
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases h : x ∈ E
      · rw [Set.indicator_of_mem h]
        exact le_trans (mul_le_of_le_one_right (by positivity) (prob_le_one _ _)) le_self_add
      · rw [Set.indicator_of_notMem h, zero_add]
        exact mul_le_mul_right (hb x h) _
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma bad_pure (x : α) (E : Set α) (h : x ∉ E) {a : ℝ≥0∞} :
    (PMF.pure x).toOuterMeasure E ≤ a := by
  classical
  rw [PMF.toOuterMeasure_pure_apply, if_neg h]
  exact zero_le

lemma of_failure (p : PMF α) (G : Set α) {δ : ℝ} (hd : 0 < δ)
    (h : p.toOuterMeasure Gᶜ ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) ≤ p.toOuterMeasure G := by
  rw [ENNReal.ofReal_sub _ hd.le, ENNReal.ofReal_one, tsub_le_iff_right]
  apply le_trans _ (add_le_add_right h _)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ G <;> simp [hx]

def γ (t : ℕ) : ℝ := 0.65 * (0.9 : ℝ)^t
lemma gap_pos (t : ℕ) : 0 < γ t := by unfold γ; positivity
lemma gap_small (t : ℕ) : γ t ≤ 0.7 := by
  unfold γ
  linarith [pow_le_one₀ (show (0 : ℝ) ≤ 0.9 by norm_num) (by norm_num : (0.9 : ℝ) ≤ 1) (n := t)]
lemma gap_next (t : ℕ) : γ (t+1) = 0.9 * γ t := by unfold γ; rw [pow_succ]; ring

def base (k : ℕ) : ℝ := 0.9 * (1.05 : ℝ)^(-(k:ℤ))
lemma base_pos (k : ℕ) : 0 < base k := by unfold base; positivity
lemma base_id (k : ℕ) : base k * 1.05^k = 0.9 := by
  unfold base
  rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

lemma odd_spec (k : ℕ) : Odd (oddFloor k) ∧ (oddFloor k : ℝ) ≤ (1.05:ℝ)^k := by
  have h : 1 ≤ ⌊(1.05 : ℝ)^k⌋₊ := Nat.le_floor (by
    simpa using one_le_pow₀ (show (1:ℝ) ≤ 1.05 by norm_num) (n := k))
  unfold oddFloor
  constructor
  · simp only [Nat.odd_iff]
    split <;> omega
  · apply le_trans _ (Nat.floor_le (by positivity : (0:ℝ) ≤ 1.05^k))
    apply Nat.cast_le.mpr
    split <;> omega

lemma first_boundary (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 0.001) :
    ∃ k : ℕ, θ * 1.05^k ≤ 0.9 ∧ 0.9 < θ * 1.05^(k+1) := by
  have h : ∃ k : ℕ, 0.9 < θ * 1.05^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (0.9/θ) (show (1:ℝ) < 1.05 by norm_num)
    exact ⟨k, (div_lt_iff₀' hθ).mp hk⟩
  have hi := Nat.find_spec h
  have hpos : 0 < Nat.find h := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, pow_zero, mul_one] at hi
    linarith)
  refine ⟨Nat.find h - 1, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel hpos]

lemma last_boundary (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ t : ℕ, ε / 5 ≤ γ t ∧ γ (t+1) < ε/5 := by
  have h : ∃ t : ℕ, γ t < ε / 5 := by
    obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (show 0 < (ε/5)/0.65 by positivity)
      (show (0.9:ℝ) < 1 by norm_num)
    exact ⟨t, (lt_div_iff₀' (by norm_num : (0:ℝ) < 0.65)).mp ht⟩
  have hi := Nat.find_spec h
  have hpos : 0 < Nat.find h := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, γ, pow_zero, mul_one] at hi
    linarith)
  refine ⟨Nat.find h - 1, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel hpos]

lemma padding {N : ℕ} {S : Finset (Fin N)} (hs : S.Nonempty) :
    0 < (padSet N S).card ∧ (padSet N S).card < paddedSize N ∧
    0 < Real.arcsin (Real.sqrt (((padSet N S).card : ℝ) / paddedSize N)) ∧
    Real.arcsin (Real.sqrt (((padSet N S).card : ℝ) / paddedSize N)) ≤ 0.001 ∧
    (paddedSize N : ℝ) * Real.sin (Real.arcsin (Real.sqrt
      (((padSet N S).card : ℝ) / paddedSize N))) ^ 2 = S.card := by
  have hk : 0 < S.card := hs.card_pos
  have hle : S.card ≤ N := by simpa using (Finset.card_le_univ S)
  have hN : 0 < N := by omega
  have hN' : 0 < paddedSize N := by unfold paddedSize; omega
  simp only [padSet, Finset.card_map]
  refine ⟨hk, by unfold paddedSize; omega, Real.arcsin_pos.mpr (by positivity), ?_⟩
  have hle' : (S.card : ℝ) ≤ N := by exact_mod_cast hle
  have hpp : 0 < (paddedSize N : ℝ) := by positivity
  have hsqrt : Real.sqrt ((S.card : ℝ) / paddedSize N) ≤ 0.0009999996 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hpp]
    unfold paddedSize
    push_cast
    linarith
  have hn := Real.sqrt_nonneg ((S.card : ℝ) / paddedSize N)
  constructor
  · apply (Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩).mpr
    have ha := (abs_le.mp (Real.sin_bound (show |(0.001:ℝ)| ≤ 1 by norm_num))).1
    norm_num at ha
    linarith
  · rw [Real.sin_arcsin (by linarith) (by linarith), Real.sq_sqrt (by positivity)]
    field_simp

lemma sin_accuracy (θ u ε : ℝ) (hθ : 0 < θ) (hθu : θ ≤ u) (hu : u ≤ 0.002)
    (he : 0 < ε) (he1 : ε < 1) (heU : u ≤ (1 + ε / 5) * θ) :
    Real.sin θ ^ 2 * (1 - ε) < Real.sin u ^ 2 ∧
      Real.sin u ^ 2 < Real.sin θ ^ 2 * (1 + ε) := by
  have hπ := Real.pi_gt_three
  have hhalf : θ/2 ≤ Real.sin θ := by
    apply le_trans _ (Real.mul_le_sin hθ.le (by linarith))
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ Real.pi_pos).mpr
      (by linarith [Real.pi_lt_four])) hθ.le
  have hp : 0 < Real.sin θ := by linarith
  have hm := Real.strictMonoOn_sin.monotoneOn (a := θ) (b := u)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθu
  constructor
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_right (by positivity : 0 < Real.sin θ ^ 2)
      (by linarith : 1-ε < 1)) (pow_le_pow_left₀ hp.le hm _)
  · have hL := (abs_le.mp (Real.abs_sin_sub_sin_le u θ)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hθu)] at hL
    have hb : Real.sin u ≤ Real.sin θ * (1 + 2 * ε / 5) := by nlinarith
    apply lt_of_le_of_lt (pow_le_pow_left₀ (hp.le.trans hm) hb 2)
    rw [mul_pow]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

def takeHi (m h : ℕ) : Bool := if (0.12:ℝ) * m ≤ (h:ℝ) then true else false

lemma update_forms {t : ℕ} {l u : ℝ} (hl : 0 < l) (hu : u = (1 + γ t) * l)
    (a : Bool) :
    let b := bracketUpdate a l u
    l ≤ b.1 ∧ b.2 ≤ u ∧ b.2 = (1 + γ (t+1)) * b.1 := by
  have hg := gap_pos t
  have hratio : u/l - 1 = γ t := by rw [hu, mul_div_cancel_right₀ _ hl.ne']; ring
  have hle : (1 + 0.9 * γ t) * l ≤ u := by rw [hu]; nlinarith
  have hp : 0 < 1 + 0.9 * γ t := by positivity
  cases a <;> simp only [bracketUpdate, Bool.false_eq_true, ↓reduceIte, hratio, gap_next]
  · exact ⟨le_rfl, hle, trivial⟩
  · exact ⟨(le_div_iff₀' hp).mpr hle, le_rfl, (mul_div_cancel₀ u hp.ne').symm⟩

lemma update_event {t : ℕ} {l u θ : ℝ} (hl : 0 < l) (hu : u = (1 + γ t) * l)
    (m h : ℕ) (hh : if 0.12 * (m : ℝ) ≤ (h : ℝ) then
                        u / (1 + 0.9 * γ t) ≤ θ ∧ θ ≤ u
                      else l ≤ θ ∧ θ ≤ (1 + 0.9 * γ t) * l) :
    let b := bracketUpdate (takeHi m h) l u
    b.1 ≤ θ ∧ θ ≤ b.2 := by
  have hratio : u/l - 1 = γ t := by rw [hu, mul_div_cancel_right₀ _ hl.ne']; ring
  unfold takeHi
  split_ifs at * <;> simpa [bracketUpdate, hratio] using hh

lemma marked_int {n : ℕ} (T : Finset (Fin n)) (hT : 0 < T.card) (hTn : T.card < n)
    (θ : ℝ) (ht : Real.arcsin (Real.sqrt ((T.card : ℝ) / n)) = θ)
    (r : ℤ) (ho : Odd r) (hr : 1 ≤ r) :
    markedProb T ((r - 1) / 2).toNat = Real.sin ((r:ℝ) * θ) ^ 2 := by
  have he : ((r - 1) / 2).toNat = (r.toNat - 1) / 2 := by omega
  have ho' : Odd r.toNat := by
    rw [Nat.odd_iff]
    obtain ⟨k,hk⟩ := ho
    omega
  have hr' : (r.toNat : ℝ) = (r:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ r))
  rw [he, (eq_1 T hT hTn _ ho').2, ht, hr']

lemma delta_pos (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) (t : ℕ) :
    0 < deltaT ε δ t := by unfold deltaT; positivity

lemma delta_id (ε δ : ℝ) (t : ℕ) : deltaT ε δ t * γ t = δ * ε / 100 := by
  unfold deltaT γ
  rw [zpow_neg, zpow_natCast]
  field_simp
  ring

lemma gap_antitone {t j : ℕ} (h : t ≤ j) : γ j ≤ γ t := by
  unfold γ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by norm_num)

lemma delta_small {t : ℕ} {ε δ : ℝ} (he : 0 < ε) (hd1 : δ < 1)
    (hε : ε/5 ≤ γ t) : deltaT ε δ t < 1 := by
  apply lt_of_mul_lt_mul_right _ (gap_pos t).le
  rw [delta_id]
  nlinarith

variable {n : ℕ}

def early (θ δ : ℝ) (k : ℕ) :=
  (coin (Real.sin ((oddFloor k : ℝ) * θ) ^ 2) (stepOneReps δ)).toOuterMeasure
    {h : ℕ | 0.95 * (stepOneReps δ : ℝ) ≤ (h : ℝ)}

def window (k₀ : ℕ) : Set (Option (ℕ × ℕ)) :=
  {o | ∃ k q, o = some (k, q) ∧ k₀ + 1 ≤ k ∧ k ≤ k₀ + 10}

lemma window_step (T : Finset (Fin n)) (hT : 0 < T.card) (hTn : T.card < n)
    (θ δ : ℝ) (ht : Real.arcsin (Real.sqrt ((T.card : ℝ) / n)) = θ)
    (k₀ : ℕ) (hlate :
        (coin (Real.sin ((oddFloor (k₀ + 10) : ℝ) * θ) ^ 2) (stepOneReps δ)).toOuterMeasure
          {h : ℕ | (h : ℝ) < 0.95 * (stepOneReps δ : ℝ)} ≤ ENNReal.ofReal (δ / 5))
    (F k q : ℕ) (hk : k ≤ k₀+10) (hF : k₀+10 < k+F) :
    (stepOne T δ F k q).toOuterMeasure (window k₀)ᶜ ≤
      (∑ j ∈ Finset.Ico k (k₀ + 1), early θ δ j) + ENNReal.ofReal (δ / 5) := by
  induction F generalizing k q with
  | zero => omega
  | succ F ih =>
    rw [stepOne, (eq_1 T hT hTn _ (odd_spec k).1).2, ht]
    by_cases he : k ≤ k₀
    · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k₀ + 1), add_assoc]
      refine bad_bind _ _ _ {h : ℕ | 0.95 * (stepOneReps δ : ℝ) ≤ (h : ℝ)}
        (le_refl _) ?_
      intro h hh
      change ¬ 0.95 * (stepOneReps δ : ℝ) ≤ (h : ℝ) at hh
      rw [if_neg hh]
      exact ih (k+1) _ (by omega) (by omega)
    rw [Finset.Ico_eq_empty_of_le (by omega : k₀+1 ≤ k), Finset.sum_empty, zero_add]
    by_cases hlast : k = k₀ + 10
    · subst k
      refine le_trans (bad_bind _ _ _ _ hlate (b := 0) ?_) (by simp)
      intro h hh
      change ¬ (h : ℝ) < 0.95 * (stepOneReps δ : ℝ) at hh
      rw [if_pos (le_of_not_gt hh)]
      refine bad_pure _ (window k₀)ᶜ ?_
      exact fun hbad => hbad ⟨_,_,rfl,by omega,le_rfl⟩
    · refine le_trans (bad_bind _ _ _ ∅ (a := 0) (b := ENNReal.ofReal (δ/5))
        (by simp) ?_) (by simp)
      intro h _
      split
      · refine bad_pure _ (window k₀)ᶜ ?_
        exact fun hbad => hbad ⟨_,_,rfl,by omega,hk⟩
      · have hi := ih (k+1) (q + stepOneReps δ * ((oddFloor k - 1) / 2)) (by omega) (by omega)
        simpa only [Finset.Ico_eq_empty_of_le (by omega : k₀ + 1 ≤ k + 1),
          Finset.sum_empty, zero_add] using hi

lemma window_bound (T : Finset (Fin n)) (hT : 0 < T.card) (hTn : T.card < n)
    (θ δ : ℝ) (ht : Real.arcsin (Real.sqrt ((T.card : ℝ) / n)) = θ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 0.001) (hd : 0 < δ) (hd1 : δ < 1)
    (k₀ : ℕ) (hk₀ : θ * 1.05^k₀ ≤ 0.9) (hk₁ : 0.9 < θ * 1.05^(k₀+1))
    (F : ℕ) (hF : k₀+10 < F) :
    (stepOne T δ F 0 0).toOuterMeasure (window k₀)ᶜ ≤ ENNReal.ofReal (δ/2) := by
  have hm : 5000 * Real.log (5/δ) ≤ (stepOneReps δ : ℝ) := Nat.le_ceil _
  have he := eqs_15_28 θ δ hθ hθ1 k₀ hk₀ hk₁ hd hd1 _ hm
  have hl := (eqs_7_12 θ δ hθ hθ1 k₀ hk₀ hk₁ hd _ hm).2
  refine le_trans (window_step T hT hTn θ δ ht k₀ hl F 0 0 (by omega) (by omega)) ?_
  rw [← Finset.range_eq_Ico]
  refine le_trans (add_le_add_left he _) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

def good (K ε : ℝ) : Set (Option (ℝ × ℕ)) :=
  {o | ∃ (Kh : ℝ) (q : ℕ), o = some (Kh,q) ∧ K * (1-ε) < Kh ∧ Kh < K * (1+ε)}

lemma good_output (K ε θ l u : ℝ) (hn : 0 < n)
    (hK : (n:ℝ) * Real.sin θ ^ 2 = K) (hθ : 0 < θ)
    (he : 0 < ε) (he1 : ε < 1) (hl : l ≤ θ) (hu : θ ≤ u)
    (hum : u ≤ 0.002) (hstop : u ≤ (1 + ε/5)*l) (q : ℕ) :
    some ((n:ℝ) * Real.sin u ^ 2,q) ∈ good K ε := by
  have hc := sin_accuracy θ u ε hθ hu hum he he1
    (hstop.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
  refine ⟨_,_,rfl,?_⟩
  rw [← hK, mul_assoc, mul_assoc]
  exact ⟨mul_lt_mul_of_pos_left hc.1 (by positivity), mul_lt_mul_of_pos_left hc.2 (by positivity)⟩

lemma second_step (T : Finset (Fin n)) (hT : 0 < T.card) (hTn : T.card < n)
    (K θ ε δ : ℝ) (ht : Real.arcsin (Real.sqrt ((T.card : ℝ) / n)) = θ)
    (hK : (n:ℝ) * Real.sin θ ^ 2 = K) (hθ : 0 < θ)
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (J : ℕ) (hj : ε / 5 ≤ γ J) (hj' : γ (J+1) < ε / 5)
    (F t q : ℕ) (l u : ℝ) (htj : t ≤ J) (hF : J < t+F)
    (hl : 0 < l) (hlo : l ≤ θ) (hhi : θ ≤ u)
    (hu : u = (1 + γ t)*l) (hum : u ≤ 0.002) :
    (stepTwo T ε δ F t l u q).toOuterMeasure (good K ε)ᶜ ≤
      ∑ j ∈ Finset.Ico t (J+1), ENNReal.ofReal (deltaT ε δ j) := by
  induction F generalizing t q l u with
  | zero => omega
  | succ F ih =>
    have hr := lemma_2 l u θ (γ t) (deltaT ε δ t) hl hlo hhi hum hu (gap_pos _)
      (gap_small _) (delta_pos ε δ he hd t) (delta_small he hd1 (hj.trans (gap_antitone htj)))
      (stepTwoReps ε δ t) (Nat.le_ceil _)
    rw [stepTwo, marked_int _ hT hTn θ ht _ hr.1 hr.2.1,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : t < J+1)]
    refine bad_bind _ _ _ _ hr.2.2.2.2.le ?_
    intro h hh
    have hg := update_event hl hu (θ := θ) (stepTwoReps ε δ t) h (not_not.mp hh)
    have hf := update_forms hl hu (takeHi (stepTwoReps ε δ t) h)
    let b := bracketUpdate (takeHi (stepTwoReps ε δ t) h) l u
    let q' := q + stepTwoReps ε δ t * ((rotR l u - 1) / 2).toNat
    change (if b.2 ≤ (1 + ε / 5) * b.1 then
        PMF.pure (some ((n : ℝ) * Real.sin b.2 ^ 2, q'))
      else stepTwo T ε δ F (t + 1) b.1 b.2 q').toOuterMeasure (good K ε)ᶜ ≤ _
    have hp : 0 < b.1 := hl.trans_le hf.1
    split
    next hstop =>
      refine bad_pure _ (good K ε)ᶜ ?_
      exact fun hbad => hbad (good_output K ε θ b.1 b.2 (by omega) hK hθ he he1
        hg.1 hg.2 (hf.2.1.trans hum) hstop q')
    next hgo =>
      have htj' : t + 1 ≤ J := by
        by_contra! hn
        have heq : t = J := by omega
        have hgap : γ (t+1) < ε / 5 := by rwa [heq]
        exact hgo (hf.2.2.le.trans (mul_le_mul_of_nonneg_right
          (add_le_add_right hgap.le _) hp.le))
      exact ih _ _ _ _ htj' (by omega) hp hg.1 hg.2 hf.2.2 (hf.2.1.trans hum)

lemma accuracy (N : ℕ) (S : Finset (Fin N)) (hs : S.Nonempty)
    (ε δ : ℝ) (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ F : ℕ, ENNReal.ofReal (1 - δ) ≤
      (approxCount N S ε δ F).toOuterMeasure (good S.card ε) := by
  let T := padSet N S
  let θ := Real.arcsin (Real.sqrt ((T.card : ℝ) / paddedSize N))
  obtain ⟨hT,hTn,hθ,hθ1,hK⟩ := padding hs
  obtain ⟨k₀,hk₀,hk₁⟩ := first_boundary θ hθ hθ1
  obtain ⟨J,hj,hj'⟩ := last_boundary ε he he1
  let F := k₀ + 11 + J
  have hfirst := window_bound T hT hTn θ δ rfl hθ hθ1 hd hd1 k₀ hk₀ hk₁ F
    (by unfold F; omega)
  refine ⟨F, of_failure _ _ hd ?_⟩
  unfold approxCount
  refine le_trans (bad_bind _ _ _ _ hfirst (b := ENNReal.ofReal (δ/2)) ?_) ?_
  · intro o ho
    obtain ⟨k,q,rfl,ha,hb⟩ := (not_not.mp ho : o ∈ window k₀)
    have hw : base k ≤ θ ∧ θ ≤ 1.65 * base k := eqs_2_6 θ hθ k₀ k hk₀ hk₁ ha hb
    refine le_trans (second_step T hT hTn S.card θ ε δ rfl hK hθ he he1 hd hd1 J hj hj'
      F 0 q (base k) (1.65 * base k) (by omega) (by unfold F; omega)
      (base_pos k) hw.1 hw.2 (by unfold γ; ring) ?_) ?_
    · change θ ≤ 0.001 at hθ1
      linarith [hw.1]
    · rw [← Finset.range_eq_Ico, ← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => (delta_pos ε δ he hd i).le)]
      exact ENNReal.ofReal_le_ofReal (eqs_30_32 ε δ he he1 hd J hj)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/- Amortization for the deterministic query counters. The first phase has a
geometric budget. The second uses the exact current gap, on every branch. -/
lemma first_cost (T : Finset (Fin n)) (δ : ℝ) (F k q j z : ℕ)
    (hz : some (j,z) ∈ (stepOne T δ F k q).support) :
    (z:ℝ) + 20 * stepOneReps δ * (1.05:ℝ)^k ≤
      q + 21 * stepOneReps δ * (1.05:ℝ)^j := by
  induction F generalizing k q with
  | zero => simp [stepOne] at hz
  | succ F ih =>
    rw [stepOne, PMF.mem_support_bind_iff] at hz
    obtain ⟨h,_,hz⟩ := hz
    have ha : (((oddFloor k - 1)/2 : ℕ) : ℝ) ≤ (1.05:ℝ)^k := by
      exact le_trans (Nat.cast_le.mpr (by omega)) (odd_spec k).2
    have hc := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (stepOneReps δ))
    split at hz
    · rw [PMF.mem_support_pure_iff] at hz
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hz)
      push_cast
      linarith
    · have hi := ih _ _ hz
      rw [pow_succ] at hi
      push_cast at hi
      linarith

lemma log_large (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1/2) : 1/2 ≤ Real.log δ⁻¹ := by
  have h : 2 ≤ δ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hd]; simpa [one_div] using hd1
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) h]

lemma first_reps (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1/2) :
    (stepOneReps δ : ℝ) ≤ 50000 * Real.log δ⁻¹ := by
  have hh := log_large δ hd hd1
  have hp : 1 ≤ 5 / δ := (le_div_iff₀ hd).mpr (by linarith)
  unfold stepOneReps
  apply le_trans (Nat.ceil_lt_add_one (mul_nonneg (by norm_num)
    (Real.log_nonneg hp))).le
  rw [Real.log_div (by norm_num) hd.ne', Real.log_inv]
  rw [Real.log_inv] at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

lemma rotation_cost {t : ℕ} {l u B : ℝ}
    (hB : 0 < B) (hb : B ≤ l) (hu : u = (1+γ t)*l) :
    ((((rotR l u - 1) / 2).toNat : ℕ) : ℝ) * B * γ t ≤ 2 := by
  have hl : 0 < l := hB.trans_le hb
  have hg := gap_pos t
  have hK : (rotK l u : ℝ) * γ t ≤ 1 := by
    have hq : l / (2 * (u - l)) = 1 / (2 * γ t) := by
      rw [hu]
      rw [show (1 + γ t) * l - l = γ t * l by ring]
      field_simp
    have hr : (rotK l u : ℝ) ≤ l / (2 * (u-l)) + 1/2 := by
      unfold rotK
      linarith [(abs_le.mp (abs_sub_round (l / (2 * (u-l))))).1]
    rw [hq] at hr
    have hq' : 1 / (2 * γ t) * γ t = 1/2 := by field_simp
    linarith [gap_small t, mul_le_mul_of_nonneg_right hr hg.le]
  let r := round ((Real.pi * (rotK l u : ℝ) / l - 1)/2)
  have hrr : (rotR l u - 1)/2 = r := by unfold rotR; unfold r; omega
  rw [hrr]
  by_cases hn : r < 0
  · rw [show r.toNat = 0 by omega]
    norm_num
  have hc : (r.toNat : ℝ) = (r:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (not_lt.mp hn))
  have hr : (r:ℝ) * l ≤ Real.pi * rotK l u / 2 := by
    have hs := (abs_le.mp (abs_sub_round ((Real.pi * (rotK l u : ℝ) / l - 1)/2))).1
    have hq : (r:ℝ) * 2 ≤ Real.pi * rotK l u / l := by unfold r; linarith
    linarith [(le_div_iff₀ hl).mp hq]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg (α := ℝ) r.toNat)) hg.le) ?_
  rw [hc]
  linarith [mul_le_mul_of_nonneg_right hr hg.le,
    mul_le_mul_of_nonneg_left hK Real.pi_pos.le, Real.pi_lt_four]

def credit (ε δ : ℝ) (t : ℕ) : ℝ :=
  5000 * (Real.log (deltaT ε δ t)⁻¹ + 12) / γ t

lemma delta_shift (ε δ : ℝ) (t : ℕ) : deltaT ε δ (t+1) * 0.9 = deltaT ε δ t := by
  apply mul_right_cancel₀ (gap_pos t).ne'
  rw [mul_assoc, ← gap_next, delta_id, delta_id]

lemma credit_step {t : ℕ} {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hd1 : δ ≤ 1/2) (hεt : ε/5 ≤ γ t) :
    2 * (stepTwoReps ε δ t : ℝ) ≤ (credit ε δ (t+1) - credit ε δ t) * γ t := by
  have hg := gap_pos t
  have ha := delta_pos ε δ he hd t
  have hb := delta_small he (show δ < 1 by linarith) hεt
  have hl : 0 ≤ Real.log (deltaT ε δ t)⁻¹ :=
    Real.log_nonneg (one_le_inv₀ ha |>.mpr hb.le)
  have hc : (stepTwoReps ε δ t : ℝ) < 250 * Real.log (deltaT ε δ t)⁻¹ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ht : Real.log (deltaT ε δ (t+1))⁻¹ =
      Real.log (deltaT ε δ t)⁻¹ + Real.log 0.9 := by
    rw [Real.log_inv, Real.log_inv, ← delta_shift ε δ t, Real.log_mul
      (delta_pos ε δ he hd (t+1)).ne' (by norm_num)]
    ring
  have hlog : -1 ≤ Real.log 0.9 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.9⁻¹)
    rw [Real.log_inv] at h
    linarith
  have heq : (credit ε δ (t+1) - credit ε δ t) * γ t =
      (5000/9) * (Real.log (deltaT ε δ t)⁻¹ + 12 + 10 * Real.log 0.9) := by
    unfold credit
    rw [ht, gap_next]
    field_simp
    ring
  rw [heq]
  linarith

lemma credit_charge {t : ℕ} {l u B ε δ : ℝ}
    (hB : 0 < B) (hb : B ≤ l) (hu : u = (1+γ t)*l)
    (he : 0 < ε) (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hεt : ε/5 ≤ γ t) :
    ((stepTwoReps ε δ t * ((rotR l u - 1) / 2).toNat : ℕ) : ℝ) * B ≤
      credit ε δ (t+1) - credit ε δ t := by
  apply le_of_mul_le_mul_right _ (gap_pos t)
  push_cast
  rw [mul_assoc, mul_assoc, ← mul_assoc _ B]
  exact le_trans (mul_le_mul_of_nonneg_left (rotation_cost hB hb hu)
    (Nat.cast_nonneg (stepTwoReps ε δ t))) (by
    rw [mul_comm]
    exact credit_step he hd hd1 hεt)

lemma terminal_credit {t : ℕ} {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hd1 : δ ≤ 1/2) (hεt : ε/5 ≤ γ t) (hstop : γ (t+1) ≤ ε/5) :
    credit ε δ (t+1) ≤ 2000000 * ε⁻¹ * Real.log δ⁻¹ := by
  have hl := log_large δ hd hd1
  have hdt := delta_pos ε δ he hd (t+1)
  have hu : (deltaT ε δ (t+1))⁻¹ ≤ 20 * δ⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hdt, mul_comm _ (deltaT ε δ (t+1)), ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hd]
    apply le_of_mul_le_mul_right _ he
    linarith [delta_id ε δ (t+1), mul_le_mul_of_nonneg_left hstop hdt.le]
  have hb := Real.log_le_log (inv_pos.mpr hdt) hu
  rw [Real.log_mul (by norm_num) (by positivity)] at hb
  have ht : Real.log 20 ≤ 19 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<20 by norm_num)]
  unfold credit
  rw [div_le_iff₀ (gap_pos _), gap_next, mul_assoc, mul_assoc, ← mul_assoc ε⁻¹,
    inv_mul_eq_div]
  field_simp
  simp only [one_div]
  linarith [mul_le_mul_of_nonneg_left hεt (show 0 ≤ Real.log δ⁻¹ by linarith),
    mul_le_mul_of_nonneg_right hb he.le, mul_le_mul_of_nonneg_right ht he.le,
    mul_le_mul_of_nonneg_right hl he.le]

lemma second_cost (T : Finset (Fin n)) (ε δ B : ℝ)
    (he : 0 < ε) (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hB : 0 < B)
    (F t q : ℕ) (l u : ℝ) (hb : B ≤ l) (hu : u = (1 + γ t)*l) (hum : u ≤ 1.65 * B)
    (hεt : ε/5 ≤ γ t) (K : ℝ) (z : ℕ)
    (hz : some (K,z) ∈ (stepTwo T ε δ F t l u q).support) :
    K ≤ (n:ℝ) * (1.65 * B)^2 ∧
    (z:ℝ)*B + credit ε δ t ≤ (q:ℝ)*B + 2000000 * ε⁻¹ * Real.log δ⁻¹ := by
  induction F generalizing t q l u with
  | zero => simp [stepTwo] at hz
  | succ F ih =>
    rw [stepTwo, PMF.mem_support_bind_iff] at hz
    obtain ⟨h,_,hz⟩ := hz
    let b := bracketUpdate (takeHi (stepTwoReps ε δ t) h) l u
    let q' := q + stepTwoReps ε δ t * ((rotR l u - 1) / 2).toNat
    change some (K,z) ∈ (if b.2 ≤ (1 + ε / 5) * b.1 then
        PMF.pure (some ((n : ℝ) * Real.sin b.2 ^ 2, q'))
      else stepTwo T ε δ F (t + 1) b.1 b.2 q').support at hz
    have hf := update_forms (hB.trans_le hb) hu (takeHi (stepTwoReps ε δ t) h)
    have hbl : B ≤ b.1 := hb.trans hf.1
    have hbu : b.2 ≤ 1.65 * B := hf.2.1.trans hum
    have hbe : b.2 = (1 + γ (t+1)) * b.1 := hf.2.2
    have hp : 0 < b.1 := hB.trans_le hbl
    have hcharge : (q':ℝ)*B + credit ε δ t ≤ (q:ℝ)*B + credit ε δ (t+1) := by
      unfold q'
      rw [Nat.cast_add, add_mul]
      linarith [credit_charge hB hb hu he hd hd1 hεt]
    split at hz
    next hstop =>
      rw [PMF.mem_support_pure_iff] at hz
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hz)
      constructor
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hb2 : 0 < b.2 := by rw [hbe]; have := gap_pos (t+1); positivity
        have hs : |Real.sin b.2| ≤ 1.65 * B := by
          exact Real.abs_sin_le_abs.trans ((abs_of_pos hb2).le.trans hbu)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      · have hgap : γ (t+1) ≤ ε/5 := by
          rw [hbe] at hstop
          linarith [le_of_mul_le_mul_right hstop hp]
        exact hcharge.trans (add_le_add_right (terminal_credit he hd hd1 hεt hgap) _)
    next hgo =>
      have hgap : ε/5 ≤ γ (t+1) := by
        rw [hbe] at hgo
        linarith [lt_of_mul_lt_mul_right (not_le.mp hgo) hp.le]
      obtain ⟨ha,hc⟩ := ih (t+1) q' b.1 b.2 hbl hbe hbu hgap hz
      exact ⟨ha, by linarith⟩

lemma scale_lower {N : ℕ} {K Kh B ε : ℝ} (hK : 0 < K)
    (he : ε ≤ 1/2) (hB : 0 < B) (ha : K * (1 - ε) < Kh)
    (hb : Kh ≤ (paddedSize N : ℝ) * (1.65 * B)^2) :
    1 < 3000 * Real.sqrt ((N:ℝ) / K) * B := by
  have hc : K/2 < (paddedSize N : ℝ) * (1.65 * B)^2 := by
    linarith [mul_le_mul_of_nonneg_left he hK.le]
  unfold paddedSize at hc
  push_cast at hc
  have hs : 1 < (3000 * Real.sqrt ((N:ℝ) / K) * B)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg B)]
  have hp : 0 ≤ 3000 * Real.sqrt ((N:ℝ) / K) * B := by positivity
  nlinarith

lemma total_cost (N : ℕ) (S : Finset (Fin N)) (hs : S.Nonempty)
    (ε δ : ℝ) (he : 0 < ε) (he1 : ε ≤ 1/2) (hd : 0 < δ) (hd1 : δ ≤ 1/2)
    (F : ℕ) (Kh : ℝ) (z : ℕ)
    (hz : some (Kh,z) ∈ (approxCount N S ε δ F).support)
    (ha : (S.card:ℝ) * (1 - ε) < Kh) :
    (z:ℝ) < 9000000000 * Real.sqrt ((N:ℝ) / S.card) * ε⁻¹ * Real.log δ⁻¹ := by
  have hK : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  unfold approxCount at hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨o,ho,hz⟩ := hz
  rcases o with _ | ⟨j,q⟩
  · simp at hz
  have hB := base_pos j
  have hl := log_large δ hd hd1
  have hL : 0 < Real.log δ⁻¹ := by linarith
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr (by linarith)
  have hfirst : (q:ℝ) * base j ≤ 1000000 * ε⁻¹ * Real.log δ⁻¹ := by
    have hq := first_cost (padSet N S) δ F 0 0 j q ho
    rw [pow_zero, Nat.cast_zero] at hq
    have hq' : (q:ℝ) ≤ 21 * stepOneReps δ * (1.05:ℝ)^j := by
      linarith [Nat.cast_nonneg (α := ℝ) (stepOneReps δ)]
    apply le_trans (mul_le_mul_of_nonneg_right hq' hB.le)
    rw [mul_assoc, mul_comm ((1.05:ℝ)^j), base_id]
    linarith [first_reps δ hd hd1, mul_le_mul_of_nonneg_right hi hL.le]
  have hg : ε / 5 ≤ γ 0 := by unfold γ; norm_num; linarith
  have hc : 0 ≤ credit ε δ 0 := by
    have hd' := delta_pos ε δ he hd 0
    have hlog := Real.log_nonneg ((one_le_inv₀ hd').mpr
      (delta_small he (show δ < 1 by linarith) hg).le)
    unfold credit
    have := gap_pos 0
    positivity
  obtain ⟨hu,hc'⟩ := second_cost (padSet N S) ε δ (base j) he hd hd1 hB F 0 q
    (base j) (1.65 * base j) le_rfl (by unfold γ; ring) le_rfl hg Kh z hz
  have hlo := scale_lower hK he1 hB ha hu
  apply lt_of_mul_lt_mul_right _ hB.le
  linarith [mul_lt_mul_of_pos_right hlo (show 0 < ε⁻¹ * Real.log δ⁻¹ by positivity)]

end CountingProof

theorem solution :
    (∀ (N : ℕ) (S : Finset (Fin N)), S.Nonempty →
      ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∃ F : ℕ, ENNReal.ofReal (1 - δ) ≤
          (approxCount N S ε δ F).toOuterMeasure
            {o : Option (ℝ × ℕ) | ∃ (Kh : ℝ) (q : ℕ), o = some (Kh, q) ∧
              (S.card : ℝ) * (1 - ε) < Kh ∧ Kh < (S.card : ℝ) * (1 + ε)}) ∧
    (∃ C : ℝ, ∀ (N : ℕ) (S : Finset (Fin N)), S.Nonempty →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
        ∀ (F : ℕ) (Kh : ℝ) (q : ℕ), some (Kh, q) ∈ (approxCount N S ε δ F).support →
          (S.card : ℝ) * (1 - ε) < Kh → Kh < (S.card : ℝ) * (1 + ε) →
            (q : ℝ) < C * Real.sqrt ((N : ℝ) / S.card) * ε⁻¹ * Real.log δ⁻¹) := by
  constructor
  · exact CountingProof.accuracy
  · refine ⟨9000000000, ?_⟩
    intro N S hs ε δ he he1 hd hd1 F Kh q hq hlow _
    exact CountingProof.total_cost N S hs ε δ he he1 hd hd1 F Kh q hq hlow

end
