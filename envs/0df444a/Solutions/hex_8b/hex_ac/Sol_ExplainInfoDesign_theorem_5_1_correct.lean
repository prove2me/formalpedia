-- Prove2me | solution 1 for ExplainInfoDesign.theorem_5_1_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:53:39.650401+00:00
-- url     : https://prove2.me/submissions/abd5d148-27d1-4131-9f0a-409448cfe590

import Mathlib
import Definitions.hex_14.hex_a4.Def_ExplainInfoDesign_Partition
import Definitions.hex_c1.hex_33.Def_ExplainInfoDesign_TentUtility
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace C51

open ExplainInfoDesign

lemma mono_cuts {a : ℕ → ℝ} {K : ℕ} (h : ∀ i < K, a i ≤ a (i+1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ K) : a i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega))

lemma cut_mem {a : ℕ → ℝ} {K : ℕ} (h0 : a 0 = 0) (hK : a K = 1) (h : ∀ i < K, a i ≤ a (i+1))
    {i : ℕ} (hi : i ≤ K) : 0 ≤ a i ∧ a i ≤ 1 := by
  constructor
  · rw [← h0]; exact mono_cuts h (Nat.zero_le _) hi
  · rw [← hK]; exact mono_cuts h hi le_rfl

lemma sig_eq_ind {K : ℕ} (π : Scheme ℝ K) (a : ℕ → ℝ) (h0 : a 0 = 0) (hK : a K = 1)
    (hm : ∀ i < K, a i ≤ a (i+1)) (hs : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθa : ∀ j ≤ K, a j ≠ θ) (i : Fin K) :
    π.sig i θ = (Ioo (a i) (a (i + 1))).indicator 1 θ := by
  classical
  set j := Nat.findGreatest (fun j => a j < θ) K with hjdef
  have hPj : a j < θ := by
    have := Nat.findGreatest_spec (P := fun j => a j < θ) (m := 0) (Nat.zero_le K) (by simpa [h0])
    simpa [hjdef] using this
  have hjK : j ≤ K := Nat.findGreatest_le K
  have hjK' : j < K := by
    rcases lt_or_eq_of_le hjK with h | h
    · exact h
    · exfalso; rw [h, hK] at hPj; linarith
  have hnext : θ < a (j + 1) := by
    have := Nat.findGreatest_is_greatest (P := fun j => a j < θ) (n := K) (k := j + 1)
      (by omega) (by omega)
    have hne := hθa (j+1) (by omega)
    push Not at this
    exact lt_of_le_of_ne this (Ne.symm hne)
  have hsj : π.sig ⟨j, hjK'⟩ θ = 1 := hs ⟨j, hjK'⟩ θ ⟨hPj, hnext⟩
  have hsum := π.sum_sig θ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hjK'⟩ : Fin K)), hsj] at hsum
  have hrest : ∀ s ∈ (Finset.univ.erase (⟨j, hjK'⟩ : Fin K)), π.sig s θ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => π.sig_nonneg s θ)).1 (by linarith)
  by_cases hij : (i : ℕ) = j
  · have : i = ⟨j, hjK'⟩ := Fin.ext hij
    subst this
    rw [hsj, indicator_of_mem (show θ ∈ Ioo (a j) (a (j+1)) from ⟨hPj, hnext⟩)]
    rfl
  · have hne : i ≠ ⟨j, hjK'⟩ := fun h => hij (by rw [h])
    rw [hrest i (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩), indicator_of_notMem]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := mono_cuts hm (show (i:ℕ) + 1 ≤ j by omega) hjK
      linarith
    · have := mono_cuts hm (show j + 1 ≤ (i:ℕ) by omega) (by omega)
      linarith

lemma sig_ae {K : ℕ} (π : Scheme ℝ K) (a : ℕ → ℝ) (h0 : a 0 = 0) (hK : a K = 1)
    (hm : ∀ i < K, a i ≤ a (i+1)) (hs : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1)
    (i : Fin K) : π.sig i =ᵐ[unifUnit] (Ioo (a i) (a (i + 1))).indicator 1 := by
  have hfin : (a '' Iic K ∪ {0, 1}).Finite :=
    ((Set.finite_Iic K).image a).union (by simp)
  have hnull : volume (a '' Iic K ∪ {0, 1}) = 0 := hfin.measure_zero _
  unfold unifUnit
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  have := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [this] with θ hθ hθI
  simp only [mem_union, mem_image, mem_Iic, mem_insert_iff, mem_singleton_iff, not_or,
    not_exists, not_and] at hθ
  obtain ⟨h1, h2, h3⟩ := hθ
  exact sig_eq_ind π a h0 hK hm hs θ (lt_of_le_of_ne hθI.1 (Ne.symm h2))
    (lt_of_le_of_ne hθI.2 h3) (fun j hj => h1 j hj) i

lemma expUtil_part {K : ℕ} (π : Scheme ℝ K) (a : ℕ → ℝ) (h0 : a 0 = 0) (hK : a K = 1)
    (hm : ∀ i < K, a i ≤ a (i+1)) (hs : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), π.sig i θ = 1)
    (u : ℝ → ℝ) :
    expUtil unifUnit u π = ∑ i : Fin K, (a (i+1) - a i) * u ((a i + a (i+1)) / 2) := by
  unfold expUtil
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hae := sig_ae π a h0 hK hm hs i
  have hab : a i ≤ a (i+1) := hm i i.2
  have h0i := (cut_mem h0 hK hm (le_of_lt i.2)).1
  have h1i := (cut_mem h0 hK hm (show (i:ℕ)+1 ≤ K from i.2)).2
  have hsub : Ioo (a i) (a (i+1)) ⊆ Icc 0 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hP : sigProb unifUnit π i = a (i+1) - a i := by
    unfold sigProb
    rw [integral_congr_ae hae, integral_indicator_one measurableSet_Ioo]
    unfold unifUnit
    rw [measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub,
      Real.volume_real_Ioo_of_le hab]
  have hM : ∫ θ, π.sig i θ • θ ∂unifUnit = (a (i+1) ^ 2 - a i ^ 2) / 2 := by
    have hae2 : (fun θ => π.sig i θ • θ) =ᵐ[unifUnit]
        (Ioo (a i) (a (i + 1))).indicator (fun θ => θ) := by
      filter_upwards [hae] with θ hθ
      rw [hθ, smul_eq_mul]
      by_cases hm' : θ ∈ Ioo (a i) (a (i+1))
      · simp [indicator_of_mem hm']
      · simp [indicator_of_notMem hm']
    rw [integral_congr_ae hae2, integral_indicator measurableSet_Ioo]
    unfold unifUnit
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_id]
  rw [hP]
  rcases eq_or_lt_of_le hab with heq | hlt
  · rw [heq]; simp
  · congr 2
    unfold postMean
    rw [hP, hM, smul_eq_mul]
    field_simp
    ring

def cutP {K : ℕ} (a : ℕ → ℝ) (i : Fin K) (θ : ℝ) : Prop :=
  ((i:ℕ) = 0 ∨ a i ≤ θ) ∧ ((i:ℕ) + 1 = K ∨ θ < a (i+1))

lemma cutP_meas {K : ℕ} (a : ℕ → ℝ) (i : Fin K) : MeasurableSet {θ | cutP a i θ} := by
  have : {θ | cutP a i θ} = ({_θ : ℝ | (i:ℕ) = 0} ∪ Ici (a i)) ∩
      ({_θ : ℝ | (i:ℕ) + 1 = K} ∪ Iio (a (i+1))) := by
    ext θ; simp [cutP]
  rw [this]
  exact ((MeasurableSet.const _).union measurableSet_Ici).inter
    ((MeasurableSet.const _).union measurableSet_Iio)

lemma cutP_exists {K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℝ) (θ : ℝ) : ∃ i : Fin K, cutP a i θ := by
  classical
  set j := Nat.findGreatest (fun j => j = 0 ∨ a j ≤ θ) (K - 1) with hj
  have hPj : j = 0 ∨ a j ≤ θ := by
    have := Nat.findGreatest_spec (P := fun j => j = 0 ∨ a j ≤ θ) (m := 0) (n := K - 1) (Nat.zero_le _)
      (Or.inl rfl)
    simpa [hj] using this
  have hjle : j ≤ K - 1 := Nat.findGreatest_le _
  refine ⟨⟨j, by omega⟩, hPj, ?_⟩
  by_cases hjK : j + 1 = K
  · exact Or.inl hjK
  · right
    have := Nat.findGreatest_is_greatest (P := fun j => j = 0 ∨ a j ≤ θ) (n := K - 1)
      (k := j + 1) (by omega) (by omega)
    simp only [not_or, not_le] at this
    exact this.2

lemma cutP_unique {K : ℕ} (a : ℕ → ℝ) (hm : ∀ i < K, a i ≤ a (i+1)) (θ : ℝ) (i i' : Fin K)
    (hi : cutP a i θ) (hi' : cutP a i' θ) : i = i' := by
  by_contra hne
  have key : ∀ x y : Fin K, cutP a x θ → cutP a y θ → (x:ℕ) < y → False := by
    intro x y hx hy hxy
    have h1 : θ < a (x+1) := by
      rcases hx.2 with h | h
      · omega
      · exact h
    have h2 : a y ≤ θ := by
      rcases hy.1 with h | h
      · omega
      · exact h
    have := mono_cuts hm (show (x:ℕ)+1 ≤ y by omega) (by omega)
    linarith
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact key i i' hi hi' h
  · exact key i' i hi' hi h

noncomputable def mkScheme (K : ℕ) (hK : 1 ≤ K) (a : ℕ → ℝ) (hm : ∀ i < K, a i ≤ a (i+1)) :
    Scheme ℝ K := by
  classical
  exact
  { sig := fun i θ => if cutP a i θ then 1 else 0
    measurable_sig := fun i => Measurable.ite (cutP_meas a i) measurable_const measurable_const
    sig_nonneg := fun i θ => by split_ifs <;> norm_num
    sum_sig := fun θ => by
      obtain ⟨j, hj⟩ := cutP_exists hK a θ
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [hj]
      · intro i _ hne
        rw [if_neg]
        intro hi
        exact hne (cutP_unique a hm θ i j hi hj) }

lemma mkScheme_part (K : ℕ) (hK : 1 ≤ K) (a : ℕ → ℝ) (hm : ∀ i < K, a i ≤ a (i+1))
    (h0 : a 0 = 0) (h1 : a K = 1) : IsIntervalPartitional K (mkScheme K hK a hm) := by
  classical
  refine ⟨a, h0, h1, hm, fun i θ hθ => ?_⟩
  show (if cutP a i θ then (1:ℝ) else 0) = 1
  rw [if_pos]
  exact ⟨Or.inr hθ.1.le, Or.inr hθ.2⟩

section Chain
variable (c : List ℕ)

noncomputable def cc (i : ℕ) : ℝ := (c.getD i 0 : ℝ)
noncomputable def CC : ℝ := (c.sum : ℝ)
noncomputable def NN : ℝ := 2 + 2 * CC c
noncomputable def SS (t : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.Ico j c.length, t i * cc c i
def IsSign (t : ℕ → ℝ) : Prop := ∀ i, t i = 1 ∨ t i = -1

lemma cc_nonneg (i : ℕ) : 0 ≤ cc c i := by unfold cc; positivity

lemma sum_cc : ∑ i ∈ Finset.range c.length, cc c i = CC c := by
  unfold cc CC
  induction c with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Nat.cast_add, ← ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

lemma CC_nonneg : 0 ≤ CC c := by unfold CC; positivity

lemma cc_le (i : ℕ) : cc c i ≤ CC c := by
  by_cases hi : i < c.length
  · rw [← sum_cc]
    exact Finset.single_le_sum (fun j _ => cc_nonneg c j) (Finset.mem_range.2 hi)
  · have h' : c.getD i 0 = 0 := List.getD_eq_default c 0 (by omega)
    have : cc c i = 0 := by unfold cc; rw [h']; simp
    rw [this]; exact CC_nonneg c

lemma Ico_sum_le (j : ℕ) : ∑ i ∈ Finset.Ico j c.length, cc c i ≤ CC c := by
  rw [← sum_cc]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  · intro i _ _; exact cc_nonneg c i

lemma SS_bound {t : ℕ → ℝ} (ht : IsSign t) (j : ℕ) : -CC c ≤ SS c t j ∧ SS c t j ≤ CC c := by
  have h : |SS c t j| ≤ CC c := by
    unfold SS
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (Ico_sum_le c j))
    rcases ht i with h | h <;> simp [h, abs_of_nonneg (cc_nonneg c i)]
  exact abs_le.1 h

lemma SS_succ (t : ℕ → ℝ) {j : ℕ} (hj : j < c.length) : SS c t j = t j * cc c j + SS c t (j+1) := by
  unfold SS; rw [Finset.sum_eq_sum_Ico_succ_bot hj]

lemma SS_len (t : ℕ → ℝ) : SS c t c.length = 0 := by unfold SS; simp

def inX (p : ℝ) : Prop := p = NN c ∨ ∃ j < c.length, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
  p = 3 * 2 ^ j * NN c + s * cc c j

def VV (y : ℝ) : Prop := ∃ j ≤ c.length, ∃ t, IsSign t ∧ y = 2 ^ (j+1) * NN c + 2 * SS c t j

def Good (y : ℝ) : Prop := VV c y ∨ (y = 0 ∧ IsPartitionYes c) ∨
  (0 < y ∧ ∀ p, inX c p → y ≤ 2 * p → y ≤ p)

lemma yes_of_SS {t : ℕ → ℝ} (ht : IsSign t) (h : SS c t 0 = 0) : IsPartitionYes c := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℤ, ∀ i, (b i : ℝ) = t i ∧ (b i = 1 ∨ b i = -1) :=
    ⟨fun i => if t i = 1 then 1 else -1, fun i => by
      rcases ht i with h | h <;> simp [h] <;> norm_num⟩
  refine ⟨fun i => b i, fun i => (hb i).2, ?_⟩
  have key : ∑ i : Fin c.length, ((b i : ℤ) : ℝ) * ((c.get i : ℕ) : ℝ) = SS c t 0 := by
    rw [show SS c t 0 = ∑ i ∈ Finset.range c.length, t i * cc c i by
      unfold SS; rw [Finset.range_eq_Ico]]
    rw [← Fin.sum_univ_eq_sum_range (fun i => t i * cc c i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(hb i).1]; unfold cc; simp
  have h2 := key.trans h
  exact_mod_cast h2

lemma pow_facts (j : ℕ) : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)

lemma inX_ge {p : ℝ} (hp : inX c p) : NN c ≤ p := by
  have hC := CC_nonneg c
  rcases hp with rfl | ⟨j, hj, s, hs, rfl⟩
  · exact le_rfl
  · have h1 := pow_facts j
    have hN : 0 ≤ NN c := by unfold NN; linarith
    have h2 : NN c ≤ 2 ^ j * NN c := by nlinarith
    have := cc_le c j
    have := cc_nonneg c j
    rcases hs with rfl | rfl <;> unfold NN at * <;> nlinarith

lemma good_step {l r : ℝ} (hr : Good c r) (hl : 0 ≤ l) (hlr : l < r)
    (hp : inX c ((l + r) / 2)) : Good c l := by
  set p := (l + r) / 2 with hpdef
  have hl' : l = 2 * p - r := by rw [hpdef]; ring
  have hrp : r ≤ 2 * p := by linarith
  have hpr : p < r := by linarith
  have hC := CC_nonneg c
  have hN : NN c = 2 + 2 * CC c := rfl
  rcases hr with ⟨j, hj, t, ht, hrj⟩ | ⟨rfl, _⟩ | ⟨_, hd⟩
  · rcases j with _ | k
    ·
      have hS := SS_bound c ht 0
      simp only [zero_add, pow_one] at hrj
      rcases hp with hpN | ⟨m, hm, s, hs, hpm⟩
      · by_cases hz : SS c t 0 = 0
        · right; left
          refine ⟨by rw [hl', hpN, hrj, hz]; ring, yes_of_SS c ht hz⟩
        · right; right
          have hlv : l = -2 * SS c t 0 := by rw [hl', hpN, hrj]; ring
          refine ⟨lt_of_le_of_ne hl (fun h => hz (by linarith)), fun p' hp' _ => ?_⟩
          have := inX_ge c hp'
          linarith
      · have hcm := cc_le c m
        have hcm0 := cc_nonneg c m
        rcases m with _ | m
        · rcases hs with rfl | rfl
          · exfalso; simp at hpm; linarith
          · right; right
            simp at hpm
            refine ⟨by linarith, fun p' hp' h2 => ?_⟩
            rcases hp' with hpN | ⟨m', hm', s', hs', hpm'⟩
            · exfalso; rw [hpN] at h2; linarith
            · have hcm' := cc_le c m'
              have hcm0' := cc_nonneg c m'
              rcases m' with _ | m'
              · rcases hs' with rfl | rfl <;> simp at hpm' <;> linarith
              · have h1 : (2:ℝ) ≤ 2 ^ (m'+1) := by
                  rw [pow_succ]; linarith [pow_facts m']
                have h3 : 2 * NN c ≤ 2 ^ (m'+1) * NN c := by nlinarith
                rcases hs' with rfl | rfl <;> linarith
        · exfalso
          have h1 : (2:ℝ) ≤ 2 ^ (m+1) := by rw [pow_succ]; linarith [pow_facts m]
          have h3 : 2 * NN c ≤ 2 ^ (m+1) * NN c := by nlinarith
          rcases hs with rfl | rfl <;> linarith
    ·
      have hk : k < c.length := by omega
      have hS := SS_bound c ht (k+1)
      have hPk : (1:ℝ) ≤ 2 ^ k := pow_facts k
      have hNk : NN c ≤ 2 ^ k * NN c := by nlinarith
      have hr2 : r = 4 * (2 ^ k * NN c) + 2 * SS c t (k+1) := by rw [hrj]; ring
      rcases hp with hpN | ⟨m, hm, s, hs, hpm⟩
      · exfalso; rw [hpN] at hrp; linarith
      · have hcm := cc_le c m
        have hcm0 := cc_nonneg c m
        rcases lt_trichotomy m k with hmk | rfl | hmk
        · exfalso
          have h1 : (2:ℝ) ^ (m+1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hmk
          have h1' : 2 * (2 ^ m * NN c) ≤ 2 ^ k * NN c := by
            have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ NN c by linarith)
            rw [pow_succ] at this; linarith
          have hNm : NN c ≤ 2 ^ m * NN c := by nlinarith [pow_facts m]
          have hpm2 : p = 3 * (2 ^ m * NN c) + s * cc c m := by rw [hpm]; ring
          rcases hs with rfl | rfl <;> linarith
        · left
          refine ⟨m, by omega, fun i => if i = m then s else -t i, fun i => ?_, ?_⟩
          · by_cases him : i = m
            · simp [him, hs]
            · simp only [him, if_false]; rcases ht i with h | h <;> simp [h]
          · rw [SS_succ c _ hk]
            have hneg : SS c (fun i => if i = m then s else -t i) (m+1) = - SS c t (m+1) := by
              unfold SS
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have : i ≠ m := by simp at hi; omega
              simp [this]
            rw [hneg, hl', hpm, hrj]; simp; ring
        · exfalso
          have h1 : (2:ℝ) ^ (k+1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hmk
          have h1' : 2 * (2 ^ k * NN c) ≤ 2 ^ m * NN c := by
            have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ NN c by linarith)
            rw [pow_succ] at this; linarith
          have hpm2 : p = 3 * (2 ^ m * NN c) + s * cc c m := by rw [hpm]; ring
          rcases hs with rfl | rfl <;> linarith
  · exfalso; linarith
  · exfalso; have := hd p hp hrp; linarith

lemma good_top : Good c (2 ^ (c.length + 1) * NN c) :=
  Or.inl ⟨c.length, le_rfl, fun _ => 1, fun _ => Or.inl rfl, by rw [SS_len]; ring⟩

lemma yes_of_good_zero (h : Good c 0) : IsPartitionYes c := by
  rcases h with ⟨j, _, t, ht, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · exfalso
    have hS := SS_bound c ht j
    have h1 : (1:ℝ) ≤ 2 ^ j := pow_facts j
    have hN : NN c = 2 + 2 * CC c := rfl
    have hC := CC_nonneg c
    have : 2 * NN c ≤ 2 ^ (j+1) * NN c := by rw [pow_succ]; nlinarith
    linarith
  · exact h
  · exact absurd h (lt_irrefl 0)

end Chain

lemma mkScheme_sig (K : ℕ) (hK : 1 ≤ K) (a : ℕ → ℝ) (hm : ∀ i < K, a i ≤ a (i+1)) :
    ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), (mkScheme K hK a hm).sig i θ = 1 := by
  classical
  intro i θ hθ
  show (if cutP a i θ then (1:ℝ) else 0) = 1
  rw [if_pos]
  exact ⟨Or.inr hθ.1.le, Or.inr hθ.2⟩

section Final
variable (c : List ℕ)

lemma mem_rs (q : ℚ) : q ∈ reductionSet c ↔ q = 1 / 2 ^ (c.length + 1) ∨ ∃ j : Fin c.length,
    q = 1 / 2 ^ (c.length + 1) * (3 * 2 ^ (j : ℕ) - (c.get j : ℚ) / (2 * (1 + (c.sum : ℚ)))) ∨
    q = 1 / 2 ^ (c.length + 1) * (3 * 2 ^ (j : ℕ) + (c.get j : ℚ) / (2 * (1 + (c.sum : ℚ)))) := by
  unfold reductionSet
  simp only [List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
    List.not_mem_nil, or_false]

noncomputable def MM : ℝ := 2 ^ (c.length + 1) * NN c

lemma NN_pos : 0 < NN c := by unfold NN; linarith [CC_nonneg c]

lemma MM_pos : 0 < MM c := by unfold MM; exact mul_pos (by positivity) (NN_pos c)

lemma cc_get (j : Fin c.length) : cc c j = ((c.get j : ℕ) : ℝ) := by unfold cc; simp

lemma cast_d : (((1 / 2 ^ (c.length + 1) : ℚ)) : ℝ) * MM c = NN c := by
  unfold MM; push_cast; field_simp

lemma cast_p (j : Fin c.length) (s : ℝ) (q : ℚ) (hs : (q : ℝ) = s * ((c.get j : ℕ) : ℝ)) :
    (((1 / 2 ^ (c.length + 1) * (3 * 2 ^ (j : ℕ) + q / (2 * (1 + (c.sum : ℚ)))) : ℚ)) : ℝ)
      * MM c = 3 * 2 ^ (j : ℕ) * NN c + s * cc c j := by
  have hT : (0:ℝ) < 1 + ((c.sum : ℕ) : ℝ) := by positivity
  rw [cc_get]
  unfold MM NN CC
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one,
    Rat.cast_natCast, hs]
  field_simp

lemma inX_of_inXr {x : ℝ} (h : ∃ q ∈ reductionSet c, (q : ℝ) = x) : inX c (x * MM c) := by
  obtain ⟨q, hq, rfl⟩ := h
  rcases (mem_rs c q).1 hq with rfl | ⟨j, rfl | rfl⟩
  · left; exact cast_d c
  · right
    refine ⟨j, j.2, -1, Or.inr rfl, ?_⟩
    rw [sub_eq_add_neg, ← neg_div]
    exact cast_p c j (-1) _ (by push_cast; ring)
  · right
    refine ⟨j, j.2, 1, Or.inl rfl, ?_⟩
    exact cast_p c j 1 _ (by push_cast; ring)

lemma inXr_of_inX {x : ℝ} (h : inX c (x * MM c)) : ∃ q ∈ reductionSet c, (q : ℝ) = x := by
  have hM := (MM_pos c).ne'
  rcases h with h | ⟨j, hj, s, hs, h⟩
  · refine ⟨_, (mem_rs c _).2 (Or.inl rfl), ?_⟩
    apply mul_right_cancel₀ hM; rw [h, cast_d]
  · rcases hs with rfl | rfl
    · refine ⟨_, (mem_rs c _).2 (Or.inr ⟨⟨j, hj⟩, Or.inr rfl⟩), ?_⟩
      apply mul_right_cancel₀ hM; rw [h, cast_p c ⟨j, hj⟩ 1 _ (by push_cast; ring)]
    · refine ⟨_, (mem_rs c _).2 (Or.inr ⟨⟨j, hj⟩, Or.inl rfl⟩), ?_⟩
      apply mul_right_cancel₀ hM
      rw [h, sub_eq_add_neg, ← neg_div, cast_p c ⟨j, hj⟩ (-1) _ (by push_cast; ring)]

lemma yes_of_cuts (K : ℕ) (a : ℕ → ℝ) (h0 : a 0 = 0) (h1 : a K = 1)
    (hm : ∀ i < K, a i ≤ a (i+1))
    (hmid : ∀ i < K, a i < a (i+1) → ∃ q ∈ reductionSet c, (q : ℝ) = (a i + a (i+1)) / 2) :
    IsPartitionYes c := by
  have hM := MM_pos c
  have key : ∀ m ≤ K, Good c (a (K - m) * MM c) := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.sub_zero, h1, one_mul]; exact good_top c
    | succ m ih =>
      intro hmK
      have hr := ih (by omega)
      have hi1 : K - m = (K - (m+1)) + 1 := by omega
      rw [hi1] at hr
      rcases eq_or_lt_of_le (hm (K - (m+1)) (by omega)) with heq | hlt
      · rw [heq]; exact hr
      · refine good_step c hr (mul_nonneg (cut_mem h0 h1 hm (by omega)).1 hM.le)
          (mul_lt_mul_of_pos_right hlt hM) ?_
        have := inX_of_inXr c (hmid _ (by omega) hlt)
        convert this using 1; ring
  have := key K le_rfl
  rw [Nat.sub_self, h0, zero_mul] at this
  exact yes_of_good_zero c this

lemma cuts_of_yes (h : IsPartitionYes c) : ∃ a : ℕ → ℝ, a 0 = 0 ∧ a (c.length + 1) = 1 ∧
    (∀ i < c.length + 1, a i ≤ a (i+1)) ∧
    ∀ i < c.length + 1, ∃ q ∈ reductionSet c, (q : ℝ) = (a i + a (i+1)) / 2 := by
  obtain ⟨b, hb, hsum⟩ := h
  let bb : ℕ → ℝ := fun i => if h : i < c.length then (b ⟨i, h⟩ : ℝ) else 1
  have hbb : IsSign bb := by
    intro i
    by_cases hi : i < c.length
    · simp only [bb, dif_pos hi]; rcases hb ⟨i, hi⟩ with h | h <;> simp [h]
    · simp [bb, dif_neg hi]
  have hS0 : SS c bb 0 = 0 := by
    have hc : (((∑ i : Fin c.length, b i * (c.get i : ℤ)) : ℤ) : ℝ) = 0 := by exact_mod_cast hsum
    push_cast at hc
    rw [← hc, show SS c bb 0 = ∑ i ∈ Finset.range c.length, bb i * cc c i by
      unfold SS; rw [Finset.range_eq_Ico], ← Fin.sum_univ_eq_sum_range (fun i => bb i * cc c i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [cc_get]
    simp [bb, i.2]
  have hC := CC_nonneg c
  have hN : NN c = 2 + 2 * CC c := rfl
  let y : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | k + 1 => 2 ^ (k+1) * NN c + 2 * ((-1) ^ k * SS c bb k)
  have hy0 : y 0 = 0 := rfl
  have hys : ∀ k, y (k+1) = 2 ^ (k+1) * NN c + 2 * ((-1) ^ k * SS c bb k) := fun k => rfl
  have hbound : ∀ k, -CC c ≤ (-1) ^ k * SS c bb k ∧ (-1) ^ k * SS c bb k ≤ CC c := by
    intro k
    have := SS_bound c hbb k
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> constructor <;> linarith
  have hM := MM_pos c
  refine ⟨fun k => y k / MM c, by simp [hy0], ?_, ?_, ?_⟩
  · simp only; rw [hys, SS_len, mul_zero, mul_zero, add_zero]
    unfold MM; exact div_self (MM_pos c).ne'
  · intro i hi
    apply div_le_div_of_nonneg_right _ hM.le
    rcases i with _ | k
    · rw [hy0, hys, pow_one, pow_zero, one_mul, hS0]; linarith [NN_pos c]
    · rw [hys, hys]
      have h1 := hbound k
      have h2 := hbound (k+1)
      have hp : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have : 2 * NN c ≤ 2 ^ (k+1) * NN c := by rw [pow_succ]; nlinarith [NN_pos c]
      rw [pow_succ 2 (k+1)]
      linarith
  · intro i hi
    apply inXr_of_inX
    have hmid : (y i / MM c + y (i+1) / MM c) / 2 * MM c = (y i + y (i+1)) / 2 := by
      field_simp
    rw [hmid]
    rcases i with _ | k
    · left; rw [hy0, hys, hS0]; simp
    · right
      have hk : k < c.length := by omega
      refine ⟨k, hk, (-1) ^ k * bb k, ?_, ?_⟩
      · rcases neg_one_pow_eq_or ℝ k with h | h <;> rcases hbb k with h' | h' <;> rw [h, h'] <;>
          norm_num
      · rw [hys, hys, SS_succ c bb hk, pow_succ (-1 : ℝ) k, pow_succ 2 (k+1), pow_succ 2 k]
        ring

lemma tsum_len (K : ℕ) (a : ℕ → ℝ) : ∑ i : Fin K, (a (i+1) - a i) = a K - a 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => a (i+1) - a i) K, Finset.sum_range_sub]

end Final

lemma mid_of_util_one {K : ℕ} (π : Scheme ℝ K) (hπ : IsIntervalPartitional K π) (u : ℝ → ℝ)
    (hu : ∀ x, u x ≤ 1) (h : expUtil unifUnit u π = 1) : ∃ a : ℕ → ℝ, a 0 = 0 ∧ a K = 1 ∧
    (∀ i < K, a i ≤ a (i+1)) ∧ ∀ i < K, a i < a (i+1) → u ((a i + a (i+1)) / 2) = 1 := by
  obtain ⟨a, h0, h1, hm, hs⟩ := hπ
  refine ⟨a, h0, h1, hm, fun i hi hlt => ?_⟩
  rw [expUtil_part π a h0 h1 hm hs u] at h
  have ht := tsum_len K a
  rw [h0, h1] at ht
  have hsum : ∑ j : Fin K, (a (j+1) - a j) * (1 - u ((a j + a (j+1)) / 2)) = 0 := by
    rw [show (∑ j : Fin K, (a (j+1) - a j) * (1 - u ((a j + a (j+1)) / 2))) =
        ∑ j : Fin K, (a (j+1) - a j) - ∑ j : Fin K, (a (j+1) - a j) * u ((a j + a (j+1)) / 2) by
      rw [← Finset.sum_sub_distrib]; congr 1; ext j; ring]
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin K) _ => mul_nonneg (sub_nonneg.2 (hm j j.2))
    (sub_nonneg.2 (hu _)))).1 hsum ⟨i, hi⟩ (Finset.mem_univ _)
  rcases mul_eq_zero.1 this with h' | h'
  · exfalso; simp at h'; linarith
  · simp at h'; linarith

lemma util_le_one {K : ℕ} (π : Scheme ℝ K) (hπ : IsIntervalPartitional K π) (u : ℝ → ℝ)
    (hu : ∀ x, u x ≤ 1) : expUtil unifUnit u π ≤ 1 := by
  obtain ⟨a, h0, h1, hm, hs⟩ := hπ
  rw [expUtil_part π a h0 h1 hm hs u]
  have ht := tsum_len K a
  rw [h0, h1, sub_zero] at ht
  rw [← ht]
  exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (sub_nonneg.2 (hm j j.2)) (hu _)

def cutSet (K : ℕ) : Set (ℕ → ℝ) :=
  {a | (∀ i, a i ∈ Icc (0:ℝ) 1) ∧ a 0 = 0 ∧ a K = 1 ∧ ∀ i < K, a i ≤ a (i+1)}

noncomputable def FF (u : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i : Fin K, (a (i+1) - a i) * u ((a i + a (i+1)) / 2)

lemma cutSet_compact (K : ℕ) : IsCompact (cutSet K) := by
  have hsub : cutSet K ⊆ univ.pi (fun _ => Icc (0:ℝ) 1) := fun a ha i _ => ha.1 i
  have hcl : IsClosed (cutSet K) := by
    have : cutSet K = univ.pi (fun _ => Icc (0:ℝ) 1) ∩ ({a | a 0 = 0} ∩ ({a | a K = 1} ∩
        ⋂ i ∈ {i | i < K}, {a : ℕ → ℝ | a i ≤ a (i+1)})) := by
      ext a
      simp only [cutSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter,
        Set.mem_Icc]
    rw [this]
    exact (isClosed_set_pi fun _ _ => isClosed_Icc).inter
      ((isClosed_eq (continuous_apply 0) continuous_const).inter
        ((isClosed_eq (continuous_apply K) continuous_const).inter
          (isClosed_biInter fun i _ => isClosed_le (continuous_apply i) (continuous_apply (i+1)))))
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

lemma FF_cont (K : ℕ) {u : ℝ → ℝ} (hu : Continuous u) : Continuous (FF u K) := by
  unfold FF
  exact continuous_finsetSum _ fun i _ => by fun_prop

lemma exists_max (K : ℕ) (hK : 1 ≤ K) {u : ℝ → ℝ} (hu : Continuous u) :
    ∃ a ∈ cutSet K, ∀ b ∈ cutSet K, FF u K b ≤ FF u K a := by
  have hne : (cutSet K).Nonempty := by
    refine ⟨fun i => if i < K then 0 else 1, fun i => ?_, by simp; omega, by simp, fun i hi => ?_⟩
    · dsimp only; split_ifs <;> simp
    · show (if i < K then (0:ℝ) else 1) ≤ if i + 1 < K then 0 else 1
      rw [if_pos hi]; split_ifs <;> norm_num
  obtain ⟨a, ha, hmax⟩ := (cutSet_compact K).exists_isMaxOn hne (FF_cont K hu).continuousOn
  exact ⟨a, ha, fun b hb => hmax hb⟩

lemma expUtil_eq_FF {K : ℕ} (π : Scheme ℝ K) (hπ : IsIntervalPartitional K π) (u : ℝ → ℝ) :
    ∃ a ∈ cutSet K, expUtil unifUnit u π = FF u K a := by
  classical
  obtain ⟨a, h0, h1, hm, hs⟩ := hπ
  refine ⟨fun i => if i ≤ K then a i else 0, ⟨fun i => ?_, by simp [h0], by simp [h1],
    fun i hi => ?_⟩, ?_⟩
  · dsimp only
    split_ifs with h
    · exact ⟨(cut_mem h0 h1 hm h).1, (cut_mem h0 h1 hm h).2⟩
    · simp
  · simp only [if_pos hi.le, if_pos (show i + 1 ≤ K by omega)]; exact hm i hi
  · rw [expUtil_part π a h0 h1 hm hs u]
    unfold FF
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [if_pos i.2.le, if_pos (show (i:ℕ) + 1 ≤ K from i.2)]

lemma mk_FF (K : ℕ) (hK : 1 ≤ K) (a : ℕ → ℝ) (ha : a ∈ cutSet K) (u : ℝ → ℝ) :
    expUtil unifUnit u (mkScheme K hK a ha.2.2.2) = FF u K a :=
  expUtil_part _ a ha.2.1 ha.2.2.1 ha.2.2.2 (mkScheme_sig K hK a ha.2.2.2) u

lemma opt_attain (K : ℕ) (hK : 1 ≤ K) {u : ℝ → ℝ} (hu : Continuous u)
    (h : OPTpart unifUnit u K = 1) : ∃ π : Scheme ℝ K, IsIntervalPartitional K π ∧
      expUtil unifUnit u π = 1 := by
  obtain ⟨a, ha, hmax⟩ := exists_max K hK hu
  have hπ0 := mkScheme_part K hK a ha.2.2.2 ha.2.1 ha.2.2.1
  have hbdd : BddAbove (range fun π : {π : Scheme ℝ K // IsIntervalPartitional K π} =>
      expUtil unifUnit u π.1) := by
    refine ⟨FF u K a, ?_⟩
    rintro _ ⟨π, rfl⟩
    obtain ⟨b, hb, he⟩ := expUtil_eq_FF π.1 π.2 u
    simp only; rw [he]; exact hmax b hb
  have : Nonempty {π : Scheme ℝ K // IsIntervalPartitional K π} := ⟨⟨_, hπ0⟩⟩
  have hle : OPTpart unifUnit u K ≤ expUtil unifUnit u (mkScheme K hK a ha.2.2.2) := by
    unfold OPTpart
    apply ciSup_le
    intro π
    obtain ⟨b, hb, he⟩ := expUtil_eq_FF π.1 π.2 u
    rw [he, mk_FF K hK a ha u]; exact hmax b hb
  have hge : expUtil unifUnit u (mkScheme K hK a ha.2.2.2) ≤ OPTpart unifUnit u K :=
    le_ciSup hbdd ⟨_, hπ0⟩
  exact ⟨_, hπ0, by linarith⟩

lemma opt_eq_one {K : ℕ} {u : ℝ → ℝ} (hu : ∀ x, u x ≤ 1) (π0 : Scheme ℝ K)
    (hπ0 : IsIntervalPartitional K π0) (h : expUtil unifUnit u π0 = 1) :
    OPTpart unifUnit u K = 1 := by
  have hbdd : BddAbove (range fun π : {π : Scheme ℝ K // IsIntervalPartitional K π} =>
      expUtil unifUnit u π.1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨π, rfl⟩
    exact util_le_one π.1 π.2 u hu
  have : Nonempty {π : Scheme ℝ K // IsIntervalPartitional K π} := ⟨⟨_, hπ0⟩⟩
  apply le_antisymm
  · exact ciSup_le fun π => util_le_one π.1 π.2 u hu
  · rw [← h]; exact le_ciSup hbdd ⟨_, hπ0⟩


lemma bin_le_one (X : List ℚ) (x : ℝ) : binUtil X x ≤ 1 := by
  unfold binUtil; rw [Set.indicator_apply]; split_ifs <;> norm_num

lemma bin_nonneg (X : List ℚ) (x : ℝ) : 0 ≤ binUtil X x := by
  unfold binUtil; rw [Set.indicator_apply]; split_ifs <;> norm_num

lemma bin_one_iff (X : List ℚ) (x : ℝ) : binUtil X x = 1 ↔ ∃ q ∈ X, (q : ℝ) = x := by
  unfold binUtil; rw [Set.indicator_apply]
  split_ifs with h
  · simp only [Pi.one_apply, true_iff]; exact h
  · simp only [zero_ne_one, false_iff]; exact h

lemma tent_cons (L : ℝ) (q : ℚ) (X : List ℚ) (x : ℝ) :
    tentUtil L (q :: X) x = max (1 - L * |x - q|) (tentUtil L X x) := rfl

lemma tent_le_one {L : ℝ} (hL : 0 ≤ L) (X : List ℚ) (x : ℝ) : tentUtil L X x ≤ 1 := by
  induction X with
  | nil => show (0:ℝ) ≤ 1; norm_num
  | cons q X ih =>
    rw [tent_cons]
    exact max_le (by nlinarith [abs_nonneg (x - q)]) ih

lemma tent_nonneg (L : ℝ) (X : List ℚ) (x : ℝ) : 0 ≤ tentUtil L X x := by
  induction X with
  | nil => show (0:ℝ) ≤ 0; exact le_rfl
  | cons q X ih => rw [tent_cons]; exact le_max_of_le_right ih

lemma tent_ge (L : ℝ) (X : List ℚ) (x : ℝ) (q : ℚ) (hq : q ∈ X) :
    1 - L * |x - q| ≤ tentUtil L X x := by
  induction X with
  | nil => simp at hq
  | cons q' X ih =>
    rw [tent_cons]
    rcases List.mem_cons.1 hq with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

lemma tent_one_of_mem {L : ℝ} (hL : 0 ≤ L) (X : List ℚ) (x : ℝ) (h : ∃ q ∈ X, (q : ℝ) = x) :
    tentUtil L X x = 1 := by
  obtain ⟨q, hq, rfl⟩ := h
  refine le_antisymm (tent_le_one hL X _) ?_
  have := tent_ge L X q q hq
  simpa using this

lemma mem_of_tent_one {L : ℝ} (hL : 0 < L) (X : List ℚ) (x : ℝ) (h : tentUtil L X x = 1) :
    ∃ q ∈ X, (q : ℝ) = x := by
  induction X with
  | nil => exfalso; change (0:ℝ) = 1 at h; norm_num at h
  | cons q X ih =>
    rw [tent_cons] at h
    rcases max_choice (1 - L * |x - q|) (tentUtil L X x) with h' | h'
    · rw [h'] at h
      have : |x - q| = 0 := by
        have : L * |x - q| = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      refine ⟨q, List.mem_cons_self, ?_⟩
      have := abs_eq_zero.1 this; linarith
    · rw [h'] at h
      obtain ⟨q', hq', e⟩ := ih h
      exact ⟨q', List.mem_cons_of_mem _ hq', e⟩

lemma tent_cont (L : ℝ) (X : List ℚ) : Continuous (tentUtil L X) := by
  induction X with
  | nil => exact continuous_const
  | cons q X ih =>
    have : tentUtil L (q :: X) = fun x : ℝ => max (1 - L * |x - (q : ℝ)|) (tentUtil L X x) := rfl
    rw [this]
    exact (continuous_const.sub (continuous_const.mul
      ((continuous_id.sub continuous_const).abs))).max ih

lemma bin_le_tent {L : ℝ} (hL : 0 ≤ L) (X : List ℚ) (x : ℝ) : binUtil X x ≤ tentUtil L X x := by
  by_cases h : ∃ q ∈ X, (q : ℝ) = x
  · rw [(bin_one_iff X x).2 h, tent_one_of_mem hL X x h]
  · have : binUtil X x = 0 := by
      unfold binUtil
      rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | ∃ q ∈ X, (q : ℝ) = x} from h)]
    rw [this]; exact tent_nonneg L X x

lemma opt_bin (K : ℕ) (hK : 1 ≤ K) (X : List ℚ) (h : OPTpart unifUnit (binUtil X) K = 1) :
    ∃ π : Scheme ℝ K, IsIntervalPartitional K π ∧ expUtil unifUnit (tentUtil 1 X) π = 1 := by
  obtain ⟨a, ha, hmax⟩ := exists_max K hK (tent_cont 1 X)
  have hπ0 := mkScheme_part K hK a ha.2.2.2 ha.2.1 ha.2.2.1
  have : Nonempty {π : Scheme ℝ K // IsIntervalPartitional K π} := ⟨⟨_, hπ0⟩⟩
  have hle : OPTpart unifUnit (binUtil X) K ≤ FF (tentUtil 1 X) K a := by
    unfold OPTpart
    apply ciSup_le
    intro π
    obtain ⟨b, hb, he⟩ := expUtil_eq_FF π.1 π.2 (binUtil X)
    rw [he]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hmax b hb)
    exact mul_le_mul_of_nonneg_left (bin_le_tent zero_le_one X _)
      (sub_nonneg.2 (hb.2.2.2 i i.2))
  have h1 := util_le_one _ hπ0 _ (tent_le_one zero_le_one X)
  rw [mk_FF K hK a ha] at h1
  refine ⟨_, hπ0, ?_⟩
  rw [mk_FF K hK a ha]; linarith

section Main
variable (c : List ℕ)

lemma core_yes (h : IsPartitionYes c) (u : ℝ → ℝ)
    (hu : ∀ x, (∃ q ∈ reductionSet c, (q : ℝ) = x) → u x = 1) :
    ∃ π : Scheme ℝ (c.length + 1), IsIntervalPartitional (c.length + 1) π ∧
      expUtil unifUnit u π = 1 := by
  obtain ⟨a, h0, h1, hm, hmid⟩ := cuts_of_yes c h
  refine ⟨mkScheme _ (by omega) a hm, mkScheme_part _ _ a hm h0 h1, ?_⟩
  rw [expUtil_part _ a h0 h1 hm (mkScheme_sig _ _ a hm) u]
  have ht := tsum_len (c.length + 1) a
  rw [h0, h1, sub_zero] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu _ (hmid i i.2), mul_one]

lemma core_no {K : ℕ} (π : Scheme ℝ K) (hπ : IsIntervalPartitional K π) (u : ℝ → ℝ)
    (hu : ∀ x, u x ≤ 1) (hu1 : ∀ x, u x = 1 → ∃ q ∈ reductionSet c, (q : ℝ) = x)
    (h : expUtil unifUnit u π = 1) : IsPartitionYes c := by
  obtain ⟨a, h0, h1, hm, hmid⟩ := mid_of_util_one π hπ u hu h
  exact yes_of_cuts c K a h0 h1 hm fun i hi hlt => hu1 _ (hmid i hi hlt)

theorem attain (c : List ℕ) (_hc : ∀ a ∈ c, 0 < a) :
    (IsPartitionYes c ↔ ∃ π : Scheme ℝ (c.length + 1), IsIntervalPartitional (c.length + 1) π ∧
        expUtil unifUnit (binUtil (reductionSet c)) π = 1) ∧
      ∀ L : ℝ, 0 < L →
        (IsPartitionYes c ↔ ∃ π : Scheme ℝ (c.length + 1), IsIntervalPartitional (c.length + 1) π ∧
          expUtil unifUnit (tentUtil L (reductionSet c)) π = 1) := by
  refine ⟨⟨fun h => core_yes c h _ fun x hx => (bin_one_iff _ x).2 hx, ?_⟩, fun L hL => ⟨fun h =>
    core_yes c h _ fun x hx => tent_one_of_mem hL.le _ x hx, ?_⟩⟩
  · rintro ⟨π, hπ, h⟩
    exact core_no c π hπ _ (bin_le_one _) (fun x hx => (bin_one_iff _ x).1 hx) h
  · rintro ⟨π, hπ, h⟩
    exact core_no c π hπ _ (tent_le_one hL.le _) (fun x hx => mem_of_tent_one hL _ x hx) h

theorem correct (c : List ℕ) (_hc : ∀ a ∈ c, 0 < a) :
    ((IsPartitionYes c ↔ OPTpart unifUnit (binUtil (reductionSet c)) (c.length + 1) = 1) ∧
       (IsPartitionYes c ↔ ∃ (K : ℕ) (π : Scheme ℝ K), IsIntervalPartitional K π ∧
          expUtil unifUnit (binUtil (reductionSet c)) π = 1)) ∧
      ∀ L : ℝ, 0 < L →
        (IsPartitionYes c ↔ OPTpart unifUnit (tentUtil L (reductionSet c)) (c.length + 1) = 1) ∧
        (IsPartitionYes c ↔ ∃ (K : ℕ) (π : Scheme ℝ K), IsIntervalPartitional K π ∧
          expUtil unifUnit (tentUtil L (reductionSet c)) π = 1) := by
  refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, ?_⟩⟩, fun L hL => ⟨⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, ?_⟩⟩⟩
  · obtain ⟨π, hπ, he⟩ := core_yes c h _ fun x hx => (bin_one_iff _ x).2 hx
    exact opt_eq_one (bin_le_one _) π hπ he
  · obtain ⟨π, hπ, he⟩ := opt_bin _ (by omega) _ h
    exact core_no c π hπ _ (tent_le_one zero_le_one _) (fun x hx => mem_of_tent_one one_pos _ x hx) he
  · exact ⟨_, core_yes c h _ fun x hx => (bin_one_iff _ x).2 hx⟩
  · rintro ⟨K, π, hπ, h⟩
    exact core_no c π hπ _ (bin_le_one _) (fun x hx => (bin_one_iff _ x).1 hx) h
  · obtain ⟨π, hπ, he⟩ := core_yes c h _ fun x hx => tent_one_of_mem hL.le _ x hx
    exact opt_eq_one (tent_le_one hL.le _) π hπ he
  · obtain ⟨π, hπ, he⟩ := opt_attain _ (by omega) (tent_cont L _) h
    exact core_no c π hπ _ (tent_le_one hL.le _) (fun x hx => mem_of_tent_one hL _ x hx) he
  · exact ⟨_, core_yes c h _ fun x hx => tent_one_of_mem hL.le _ x hx⟩
  · rintro ⟨K, π, hπ, h⟩
    exact core_no c π hπ _ (tent_le_one hL.le _) (fun x hx => mem_of_tent_one hL _ x hx) h

end Main

end C51

open ExplainInfoDesign

theorem solution (c : List ℕ) (hc : ∀ a ∈ c, 0 < a) :
    ((IsPartitionYes c ↔ OPTpart unifUnit (binUtil (reductionSet c)) (c.length + 1) = 1) ∧
       (IsPartitionYes c ↔ ∃ (K : ℕ) (π : Scheme ℝ K), IsIntervalPartitional K π ∧
          expUtil unifUnit (binUtil (reductionSet c)) π = 1)) ∧
      ∀ L : ℝ, 0 < L →
        (IsPartitionYes c ↔ OPTpart unifUnit (tentUtil L (reductionSet c)) (c.length + 1) = 1) ∧
        (IsPartitionYes c ↔ ∃ (K : ℕ) (π : Scheme ℝ K), IsIntervalPartitional K π ∧
          expUtil unifUnit (tentUtil L (reductionSet c)) π = 1) :=
  C51.correct c hc

