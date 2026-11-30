-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:38:42.688652+00:00
-- url     : https://prove2.me/submissions/5e780447-d01a-40ab-82fd-86dbfeb25872

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_d0.hex_43.Def_IntroDelayAMDP_trajProb
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj
import Definitions.hex_09.hex_d9.Def_IntroDelayAMDP_empDist
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_c3.hex_c8.Def_IntroDelayAMDP_tapeFilt
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
import Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_56.hex_ee.Def_IntroDelayAMDP_goodEvent
import Definitions.hex_fa.hex_6a.Def_IntroDelayAMDP_coverEvent
namespace A1Aux
lemma sqrt_add_le' (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
lemma psi_bound (μ : ℝ) (hμ : |μ| ≤ 1) :
    Real.exp μ - 1 - μ ≤ μ ^ 2 / 2 + 2 / 9 * |μ| ^ 3 := by
  have h := Real.exp_bound hμ (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have := (abs_le.mp h).2
  nlinarith [this]
lemma lam_choice (v β : ℝ) (hv : 0 ≤ v) (hβ : 0 < β) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      v * (l ^ 2 / 2 + 2 / 9 * l ^ 3) - l * (Real.sqrt (2 * v * β) + β) ≤ -β := by
  by_cases hc : 2 * β ≤ v
  · have hv0 : 0 < v := by linarith
    refine ⟨Real.sqrt (2 * β / v), Real.sqrt_nonneg _, ?_, ?_⟩
    · rw [Real.sqrt_le_one]; rw [div_le_one hv0]; exact hc
    · set l := Real.sqrt (2 * β / v) with hl
      have hl0 : 0 ≤ l := Real.sqrt_nonneg _
      have hl2 : l ^ 2 = 2 * β / v := Real.sq_sqrt (by positivity)
      have hvl : v * l ^ 2 = 2 * β := by rw [hl2]; field_simp
      have hprod : l * Real.sqrt (2 * v * β) = 2 * β := by
        rw [hl, ← Real.sqrt_mul (by positivity)]
        have : 2 * β / v * (2 * v * β) = (2 * β) ^ 2 := by field_simp
        rw [this, Real.sqrt_sq (by linarith)]
      have : v * (l ^ 2 / 2 + 2 / 9 * l ^ 3) = β + 4 / 9 * l * β := by
        linear_combination (1 / 2 + 2 / 9 * l) * hvl
      nlinarith [hprod, this, hl0, hβ]
  · push Not at hc
    refine ⟨1, by norm_num, le_refl _, ?_⟩
    have hs : v ≤ Real.sqrt (2 * v * β) := by
      have := Real.abs_le_sqrt (x := v) (y := 2 * v * β) (by nlinarith)
      rwa [abs_of_nonneg hv] at this
    nlinarith
lemma conversion (n p β c : ℝ) (hn : 0 < n) (hp : 0 ≤ p) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (h : |c - p * n| ≤ Real.sqrt (2 * n * p * β) + β) :
    |p - c / n| ≤ 2 * Real.sqrt (c / n * β / n) + 5 * β / n := by
  have hb0 : 0 ≤ β / n := by positivity
  have hq0 : 0 ≤ c / n := by positivity
  have hxeq : |p - c / n| = |c - p * n| / n := by
    rw [show p - c / n = -(c - p * n) / n by field_simp; ring, abs_div, abs_neg, abs_of_pos hn]
  have h1 : |p - c / n| ≤ Real.sqrt (2 * p * (β / n)) + β / n := by
    rw [hxeq, div_le_iff₀ hn]
    have e : 2 * n * p * β = (2 * p * (β / n)) * n ^ 2 := by field_simp
    have : Real.sqrt (2 * p * (β / n)) * n = Real.sqrt (2 * n * p * β) := by
      rw [e, Real.sqrt_mul (by positivity) (n ^ 2), Real.sqrt_sq hn.le]
    rw [add_mul, this, div_mul_cancel₀ _ hn.ne']; exact h
  have hpq : p ≤ c / n + |p - c / n| := by
    have := le_abs_self (p - c / n); linarith
  have hx0 : 0 ≤ |p - c / n| := abs_nonneg _
  have h2 : Real.sqrt (2 * p * (β / n)) ≤
      Real.sqrt (2 * (c / n) * (β / n)) + Real.sqrt (2 * |p - c / n| * (β / n)) := by
    calc Real.sqrt (2 * p * (β / n))
        ≤ Real.sqrt (2 * (c / n) * (β / n) + 2 * |p - c / n| * (β / n)) := by
          apply Real.sqrt_le_sqrt; nlinarith
      _ ≤ _ := sqrt_add_le' _ _ (by positivity) (by positivity)
  have h3 : Real.sqrt (2 * |p - c / n| * (β / n)) ≤ |p - c / n| / 4 + 2 * (β / n) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (|p - c / n| / 4 - 2 * (β / n))]
  have h4 : Real.sqrt (2 * (c / n) * (β / n)) = Real.sqrt 2 * Real.sqrt (c / n * β / n) := by
    rw [← Real.sqrt_mul (by norm_num)]; ring_nf
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hqb : 0 ≤ Real.sqrt (c / n * β / n) := Real.sqrt_nonneg _
  have : 5 * β / n = 5 * (β / n) := by ring
  rw [this]
  nlinarith
end A1Aux
namespace A1Aux
open MeasureTheory
lemma prod_bdd {Ω : Type*} (X : ℕ → Ω → ℝ) (hXb : ∀ k, ∃ B, ∀ ω, |X k ω| ≤ B) :
    ∀ n, ∃ B, ∀ ω, |∏ k ∈ Finset.range n, X k ω| ≤ B := by
  intro n
  induction n with
  | zero => exact ⟨1, fun ω => by simp⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨B', hB'⟩ := hXb n
    refine ⟨B * B', fun ω => ?_⟩
    rw [Finset.prod_range_succ, abs_mul]
    exact mul_le_mul (hB ω) (hB' ω) (abs_nonneg _) ((abs_nonneg _).trans (hB ω))
lemma prod_condExp_le_one {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hF : ∀ k, F k ≤ m0)
    (hmono : ∀ k k', k ≤ k' → F k ≤ F k') (X : ℕ → Ω → ℝ) (hX0 : ∀ k ω, 0 ≤ X k ω)
    (hXb : ∀ k, ∃ B, ∀ ω, |X k ω| ≤ B) (hXm : ∀ k, Measurable[F (k + 1)] (X k))
    (hce : ∀ k, μ[X k | F k] ≤ᵐ[μ] 1) :
    ∀ n, ∫ ω, ∏ k ∈ Finset.range n, X k ω ∂μ ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    set f : Ω → ℝ := fun ω => ∏ k ∈ Finset.range n, X k ω with hf
    have hfm : Measurable[F n] f := by
      apply Finset.measurable_prod
      intro k hk
      exact (hXm k).mono (hmono _ _ (Finset.mem_range.mp hk)) le_rfl
    have hfm0 : Measurable f := hfm.mono (hF n) le_rfl
    obtain ⟨B, hB⟩ := prod_bdd X hXb n
    obtain ⟨B', hB'⟩ := hXb n
    have hgm : Measurable (X n) := (hXm n).mono (hF _) le_rfl
    have hgi : Integrable (X n) μ :=
      Integrable.of_bound hgm.aestronglyMeasurable B' (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hB' ω)
    have hfi : Integrable f μ :=
      Integrable.of_bound hfm0.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hB ω)
    have hfgi : Integrable (f * X n) μ := by
      refine Integrable.of_bound (hfm0.mul hgm).aestronglyMeasurable (B * B')
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB ω) (hB' ω) (abs_nonneg _) ((abs_nonneg _).trans (hB ω))
    have heq : (fun ω => ∏ k ∈ Finset.range (n + 1), X k ω) = f * X n := by
      funext ω; simp [hf, Finset.prod_range_succ]
    rw [heq]
    haveI : SigmaFinite (μ.trim (hF n)) := inferInstance
    rw [← integral_condExp (hF n)]
    have hce' : μ[f * X n | F n] =ᵐ[μ] f * μ[X n | F n] :=
      condExp_mul_of_stronglyMeasurable_left hfm.stronglyMeasurable hfgi hgi
    have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Finset.prod_nonneg fun k _ => hX0 k ω
    have hbd : ∀ᵐ ω ∂μ, (μ[f * X n | F n]) ω ≤ f ω := by
      filter_upwards [hce', hce n] with ω h1 h2
      rw [h1]; simp only [Pi.mul_apply, Pi.one_apply] at h2 ⊢
      calc f ω * (μ[X n | F n]) ω ≤ f ω * 1 := mul_le_mul_of_nonneg_left h2 (hf0 ω)
        _ = f ω := mul_one _
    calc ∫ ω, (μ[f * X n | F n]) ω ∂μ ≤ ∫ ω, f ω ∂μ :=
          integral_mono_ae integrable_condExp hfi hbd
      _ ≤ 1 := ih
end A1Aux
namespace A1Aux
open IntroDelayAMDP
lemma trajProb_snoc {St A : Type} [DecidableEq St] {H : ℕ} (L : LayeredSpace St H)
    (P : St → A → St → ℝ) (π : St → A → ℝ) (h : ℕ) (t' : Fin (h + 1) → St × A) (x : St × A) :
    trajProb L P π (Fin.snoc t' x : Fin (h + 2) → St × A) =
      trajProb L P π t' * P (t' (Fin.last h)).1 (t' (Fin.last h)).2 x.1 * π x.1 x.2 := by
  unfold trajProb
  have h0 : (Fin.snoc t' x : Fin (h + 2) → St × A) 0 = t' 0 := by
    have : (0 : Fin (h + 2)) = Fin.castSucc (0 : Fin (h + 1)) := rfl
    rw [this, Fin.snoc_castSucc]
  rw [h0, Fin.prod_univ_castSucc (fun i : Fin (h + 1) => P _ _ _),
    Fin.prod_univ_castSucc (fun i : Fin (h + 2) => π _ _)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
  have : ∀ i : Fin h, (Fin.snoc t' x : Fin (h + 2) → St × A) i.castSucc.succ = t' i.succ := by
    intro i
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  simp only [this]
  ring
open Classical in
lemma sum_next {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ) (hπ : IsPolicy π)
    (h : ℕ) (s : St) (a : A) (g : St → ℝ) :
    ∑ t : Fin (h + 2) → St × A, trajProb L P π t *
        (if t (Fin.last h).castSucc = (s, a) then g (t (Fin.last (h + 1))).1 else 0) =
      (∑ t' : Fin (h + 1) → St × A, trajProb L P π t' *
        (if t' (Fin.last h) = (s, a) then 1 else 0)) * ∑ s'', P s a s'' * g s'' := by
  have hE : ∀ y : (St × A) × (Fin (h + 1) → St × A),
      (Fin.snocEquiv (fun _ : Fin (h + 2) => St × A)) y = Fin.snoc y.2 y.1 := fun y => rfl
  rw [← (Fin.snocEquiv (fun _ : Fin (h + 2) => St × A)).sum_comp, Fintype.sum_prod_type_right]
  simp only [hE]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t' _
  simp only [Fin.snoc_castSucc, Fin.snoc_last, trajProb_snoc]
  by_cases ht : t' (Fin.last h) = (s, a)
  · simp only [ht, if_true, mul_one]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s'' _
    have hs := (hπ s'').2
    calc ∑ a'' : A, trajProb L P π t' * P s a s'' * π s'' a'' * g s''
        = trajProb L P π t' * (P s a s'' * g s'') * ∑ a'' : A, π s'' a'' := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      _ = _ := by rw [hs]; ring
  · simp [ht]
end A1Aux
namespace A1Aux
open IntroDelayAMDP
section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
  (ω : Tape St A K H)
lemma obs_succ_visit (j : ℕ) (s : St) (a : A)
    (hv : alg1Traj L P ℓ p ω j (L.layer s) = (s, a)) (hH : L.layer s + 1 < H) :
    (runState L P ℓ p ω (j + 1)).obs s a =
      (runState L P ℓ p ω j).obs s a ++ [(alg1Traj L P ℓ p ω j (L.layer s + 1)).1] := by
  have hv' : sampleTraj L P (expPolicy p.eta (runState L P ℓ p ω j).cumG) (coins ω j).act
      (coins ω j).nxt (Classical.arbitrary A) (L.layer s) = (s, a) := hv
  simp only [runState, algStep]
  rw [if_pos ⟨hv', hH⟩]
  rfl
lemma obs_succ_novisit (j : ℕ) (s : St) (a : A)
    (hv : ¬ (alg1Traj L P ℓ p ω j (L.layer s) = (s, a) ∧ L.layer s + 1 < H)) :
    (runState L P ℓ p ω (j + 1)).obs s a = (runState L P ℓ p ω j).obs s a := by
  have hv' : ¬ (sampleTraj L P (expPolicy p.eta (runState L P ℓ p ω j).cumG) (coins ω j).act
      (coins ω j).nxt (Classical.arbitrary A) (L.layer s) = (s, a) ∧ L.layer s + 1 < H) := hv
  simp only [runState, algStep]
  rw [if_neg hv']
lemma obs_nil_of_last (s : St) (a : A) (hH : ¬ L.layer s + 1 < H) :
    ∀ j, (runState L P ℓ p ω j).obs s a = [] := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [obs_succ_novisit L P ℓ p ω j s a (fun h => hH h.2), ih]
open Classical in
noncomputable def Vv (s : St) (a : A) (k : ℕ) : ℝ :=
  if alg1Traj L P ℓ p ω k (L.layer s) = (s, a) then 1 else 0
open Classical in
noncomputable def Yv (s : St) (s' : St) (k : ℕ) : ℝ :=
  if (alg1Traj L P ℓ p ω k (L.layer s + 1)).1 = s' then 1 else 0
noncomputable def Nv (s : St) (a : A) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, Vv L P ℓ p ω s a i
open Classical in
noncomputable def Wv (s : St) (a : A) (n : ℕ) (k : ℕ) : ℝ :=
  if Nv L P ℓ p ω s a k < n then 1 else 0
noncomputable def Np (s : St) (a : A) (n : ℕ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, Wv L P ℓ p ω s a n k * Vv L P ℓ p ω s a k
noncomputable def Cp (s : St) (a : A) (s' : St) (n : ℕ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, Wv L P ℓ p ω s a n k * Vv L P ℓ p ω s a k * Yv L P ℓ p ω s s' k
lemma Vv_01 (s : St) (a : A) (k : ℕ) :
    Vv L P ℓ p ω s a k = 0 ∨ Vv L P ℓ p ω s a k = 1 := by
  unfold Vv; split_ifs <;> simp
lemma Nv_mono (s : St) (a : A) {j k : ℕ} (hjk : j ≤ k) :
    Nv L P ℓ p ω s a j ≤ Nv L P ℓ p ω s a k := by
  unfold Nv
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hjk)
  intro i _ _; rcases Vv_01 L P ℓ p ω s a i with h | h <;> simp [h]
lemma Nv_le (s : St) (a : A) (j : ℕ) : Nv L P ℓ p ω s a j ≤ j := by
  unfold Nv
  calc ∑ i ∈ Finset.range j, Vv L P ℓ p ω s a i ≤ ∑ i ∈ Finset.range j, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _; rcases Vv_01 L P ℓ p ω s a i with h | h <;> simp [h]
    _ = j := by simp
lemma obs_struct (s : St) (a : A) (s' : St) (n : ℕ) (hH : L.layer s + 1 < H) :
    ∀ j, (((runState L P ℓ p ω j).obs s a).length : ℝ) = Nv L P ℓ p ω s a j ∧
      ((((runState L P ℓ p ω j).obs s a).take n).count s' : ℝ) = Cp L P ℓ p ω s a s' n j ∧
      ((min ((runState L P ℓ p ω j).obs s a).length n : ℕ) : ℝ) = Np L P ℓ p ω s a n j := by
  intro j
  induction j with
  | zero => simp [runState, initState, Nv, Cp, Np]
  | succ j ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [Nv, Cp, Np, Finset.sum_range_succ]
    simp only [Nv, Cp, Np] at ih1 ih2 ih3
    by_cases hv : alg1Traj L P ℓ p ω j (L.layer s) = (s, a)
    · rw [obs_succ_visit L P ℓ p ω j s a hv hH]
      have hV : Vv L P ℓ p ω s a j = 1 := by simp [Vv, hv]
      set l := (runState L P ℓ p ω j).obs s a
      set y := (alg1Traj L P ℓ p ω j (L.layer s + 1)).1
      have hW : Wv L P ℓ p ω s a n j = if l.length < n then 1 else 0 := by
        have e : Nv L P ℓ p ω s a j = l.length := by unfold Nv; rw [ih1]
        unfold Wv; simp only [e, Nat.cast_lt]
      have hY : Yv L P ℓ p ω s s' j = if y = s' then 1 else 0 := rfl
      rw [hV, hW, hY]
      refine ⟨by simp [ih1], ?_, ?_⟩
      · by_cases hl : l.length < n
        · rw [List.take_of_length_le (show (l ++ [y]).length ≤ n by simp; omega)]
          rw [List.take_of_length_le hl.le] at ih2
          rw [List.count_append, if_pos hl]
          push_cast
          rw [ih2]
          by_cases hy : y = s' <;> simp [hy, List.count_singleton]
        · push Not at hl
          rw [List.take_append_of_le_length hl]
          simp [if_neg (not_lt.mpr hl), ih2]
      · by_cases hl : l.length < n
        · simp only [if_pos hl, List.length_append, List.length_singleton]
          rw [← ih3]
          rw [min_eq_left (by omega), min_eq_left hl.le]
          push_cast; ring
        · push Not at hl
          simp only [if_neg (not_lt.mpr hl), List.length_append, List.length_singleton]
          rw [← ih3, min_eq_right (by omega), min_eq_right hl]; ring
    · rw [obs_succ_novisit L P ℓ p ω j s a (fun h => hv h.1)]
      have hV : Vv L P ℓ p ω s a j = 0 := by simp [Vv, hv]
      rw [hV]; simp [ih1, ih2, ih3]
lemma frozen (s : St) (a : A) (s' : St) (n : ℕ) (j K' : ℕ) (hjK : j ≤ K')
    (hn : (n : ℝ) ≤ Nv L P ℓ p ω s a j) :
    Np L P ℓ p ω s a n K' = Np L P ℓ p ω s a n j ∧
      Cp L P ℓ p ω s a s' n K' = Cp L P ℓ p ω s a s' n j := by
  have hW : ∀ k, j ≤ k → Wv L P ℓ p ω s a n k = 0 := by
    intro k hk
    unfold Wv
    rw [if_neg]; exact not_lt.mpr (hn.trans (Nv_mono L P ℓ p ω s a hk))
  unfold Np Cp
  constructor
  · rw [← Finset.sum_range_add_sum_Ico _ hjK]
    rw [Finset.sum_eq_zero (s := Finset.Ico j K')
      (fun k hk => by rw [hW k (Finset.mem_Ico.mp hk).1]; ring), add_zero]
  · rw [← Finset.sum_range_add_sum_Ico _ hjK]
    rw [Finset.sum_eq_zero (s := Finset.Ico j K')
      (fun k hk => by rw [hW k (Finset.mem_Ico.mp hk).1]; ring), add_zero]
end
end A1Aux
namespace A1Aux
open IntroDelayAMDP MeasureTheory
lemma expPolicy_isPolicy {St A : Type} [Fintype A] [Nonempty A] (η : ℝ) (G : St → A → ℝ) :
    IsPolicy (expPolicy η G) := by
  intro s
  have hpos : 0 < ∑ a', Real.exp (-η * G s a') :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  unfold expPolicy
  rw [← Finset.sum_div, div_self hpos.ne']
lemma trajProb_nonneg {St A : Type} [DecidableEq St] {H : ℕ} (L : LayeredSpace St H)
    (P : St → A → St → ℝ) (hP : ∀ s a s', 0 ≤ P s a s') (π : St → A → ℝ) (hπ : ∀ s a, 0 ≤ π s a)
    {h : ℕ} (t : Fin (h + 1) → St × A) : 0 ≤ trajProb L P π t := by
  unfold trajProb
  apply mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun i _ => hP _ _ _))
    (Finset.prod_nonneg fun i _ => hπ _ _)
lemma mgf_bern (q μ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * Real.exp (μ * (1 - q)) + (1 - q) * Real.exp (-μ * q) ≤
      Real.exp (q * (Real.exp μ - 1 - μ)) := by
  have e1 : Real.exp (μ * (1 - q)) = Real.exp μ * Real.exp (-μ * q) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (q * (Real.exp μ - 1 - μ)) = Real.exp (q * (Real.exp μ - 1)) * Real.exp (-μ * q) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  have := Real.add_one_le_exp (q * (Real.exp μ - 1))
  have hE := Real.exp_pos (-μ * q)
  nlinarith
lemma abs_prod3_le (x y z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : |z| ≤ 1) :
    |x * y * z| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
  calc x * y * |z| ≤ 1 * 1 * 1 := by
        apply mul_le_mul (mul_le_mul hx.2 hy.2 hy.1 (by norm_num)) hz (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num
open Classical in
lemma step_sum_le_one {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) (s' : St) (hH : L.layer s + 1 < H)
    (μ : ℝ) (w : ℝ) (hw : w = 0 ∨ w = 1) :
    ∑ t : Fin (L.layer s + 1 + 1) → St × A, trajProb L P π t *
      Real.exp (μ * (w * (if t (Fin.last (L.layer s)).castSucc = (s, a) then (1 : ℝ) else 0) *
          ((if (t (Fin.last (L.layer s + 1))).1 = s' then (1 : ℝ) else 0) - P s a s')) -
        P s a s' * (Real.exp μ - 1 - μ) *
          (w * (if t (Fin.last (L.layer s)).castSucc = (s, a) then (1 : ℝ) else 0))) ≤ 1 := by
  have htot := (Infra.trajProb_sums L P hP π hπ).1 (L.layer s + 1) hH
  set q := P s a s' with hq
  set φ := q * (Real.exp μ - 1 - μ) with hφ
  have hrow : ∑ s'', P s a s'' = 1 := hP.2.2 s a hH
  have hq0 : 0 ≤ q := hP.1 s a s'
  have hq1 : q ≤ 1 := by
    rw [← hrow]; exact Finset.single_le_sum (fun i _ => hP.1 s a i) (Finset.mem_univ s')
  rcases hw with hw | hw
  · simp only [hw, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
    rw [htot]
  · subst hw
    have hsplit : ∀ t : Fin (L.layer s + 1 + 1) → St × A,
        trajProb L P π t *
          Real.exp (μ * (1 * (if t (Fin.last (L.layer s)).castSucc = (s, a) then (1 : ℝ) else 0) *
              ((if (t (Fin.last (L.layer s + 1))).1 = s' then (1 : ℝ) else 0) - q)) -
            φ * (1 * (if t (Fin.last (L.layer s)).castSucc = (s, a) then (1 : ℝ) else 0))) =
        trajProb L P π t + trajProb L P π t *
          (if t (Fin.last (L.layer s)).castSucc = (s, a) then
            (fun x => Real.exp (μ * ((if x = s' then (1 : ℝ) else 0) - q) - φ) - 1)
              (t (Fin.last (L.layer s + 1))).1 else 0) := by
      intro t
      by_cases hc : t (Fin.last (L.layer s)).castSucc = (s, a)
      · simp only [hc, if_true]; ring_nf
      · simp only [hc, if_false]; simp
    have hsn := sum_next L P π hπ (L.layer s) s a
      (fun x => Real.exp (μ * ((if x = s' then (1 : ℝ) else 0) - q) - φ) - 1)
    rw [Finset.sum_congr rfl (fun t _ => hsplit t), Finset.sum_add_distrib, htot]
    erw [hsn]
    have hpre : 0 ≤ ∑ t' : Fin (L.layer s + 1) → St × A, trajProb L P π t' *
        (if t' (Fin.last (L.layer s)) = (s, a) then 1 else 0) := by
      apply Finset.sum_nonneg; intro t' _
      apply mul_nonneg (trajProb_nonneg L P hP.1 π (fun s a => (hπ s).1 a) t')
      split_ifs <;> norm_num
    have hinner : ∑ s'', P s a s'' *
        (Real.exp (μ * ((if s'' = s' then (1 : ℝ) else 0) - q) - φ) - 1) ≤ 0 := by
      have e : ∀ s'', P s a s'' * (Real.exp (μ * ((if s'' = s' then (1 : ℝ) else 0) - q) - φ) - 1) =
          P s a s'' * (Real.exp (-μ * q - φ) - 1) +
            (if s'' = s' then P s a s'' * (Real.exp (μ * (1 - q) - φ) - Real.exp (-μ * q - φ))
              else 0) := by
        intro s''
        by_cases h : s'' = s'
        · simp only [h, if_true]; ring_nf
        · simp only [h, if_false]; ring_nf
      rw [Finset.sum_congr rfl (fun s'' _ => e s''), Finset.sum_add_distrib, ← Finset.sum_mul,
        hrow, Finset.sum_ite_eq' Finset.univ s', if_pos (Finset.mem_univ _)]
      rw [← hq]
      have h1 : Real.exp (-μ * q - φ) = Real.exp (-μ * q) * Real.exp (-φ) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (μ * (1 - q) - φ) = Real.exp (μ * (1 - q)) * Real.exp (-φ) := by
        rw [← Real.exp_add]; ring_nf
      have hm := mgf_bern q μ hq0 hq1
      have hφe : Real.exp φ * Real.exp (-φ) = 1 := by rw [← Real.exp_add]; simp
      rw [h1, h2]
      have hpos := Real.exp_pos (-φ)
      nlinarith
    nlinarith [mul_nonneg hpre (neg_nonneg.mpr hinner)]
section Ev
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
include hP
lemma meas_V (s : St) (a : A) (k : ℕ) :
    Measurable[tapeFilt St A K H (k + 1)] (fun ω => Vv L P ℓ p ω s a k) := by
  obtain ⟨-, -, -, htraj, -⟩ := Infra.tape_measurability (K := K) L P hP ℓ p
  exact Measurable.ite (htraj k (L.layer s) (s, a)) measurable_const measurable_const
lemma meas_Y (s s' : St) (k : ℕ) :
    Measurable[tapeFilt St A K H (k + 1)] (fun ω => Yv L P ℓ p ω s s' k) := by
  obtain ⟨-, -, -, htraj, -⟩ := Infra.tape_measurability (K := K) L P hP ℓ p
  have hset : MeasurableSet[tapeFilt St A K H (k + 1)]
      {ω : Tape St A K H | (alg1Traj L P ℓ p ω k (L.layer s + 1)).1 = s'} := by
    have : {ω : Tape St A K H | (alg1Traj L P ℓ p ω k (L.layer s + 1)).1 = s'} =
        ⋃ a' : A, {ω | alg1Traj L P ℓ p ω k (L.layer s + 1) = (s', a')} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h; exact ⟨(alg1Traj L P ℓ p ω k (L.layer s + 1)).2, by rw [← h]⟩
      · rintro ⟨a', h⟩; rw [h]
    rw [this]; exact MeasurableSet.iUnion fun a' => htraj k _ _
  exact Measurable.ite hset measurable_const measurable_const
lemma meas_N (s : St) (a : A) (k : ℕ) :
    Measurable[tapeFilt St A K H k] (fun ω => Nv L P ℓ p ω s a k) := by
  obtain ⟨-, hmono, -, -, -⟩ := Infra.tape_measurability (K := K) L P hP ℓ p
  unfold Nv
  apply Finset.measurable_sum
  intro i hi
  exact (meas_V L P hP ℓ p s a i).mono (hmono _ _ (Finset.mem_range.mp hi)) le_rfl
lemma meas_W (s : St) (a : A) (n : ℕ) (k : ℕ) :
    Measurable[tapeFilt St A K H k] (fun ω => Wv L P ℓ p ω s a n k) := by
  exact Measurable.ite (measurableSet_lt (meas_N L P hP ℓ p s a k) measurable_const)
    measurable_const measurable_const
omit hP in
lemma Wv_01 (ω : Tape St A K H) (s : St) (a : A) (n k : ℕ) :
    Wv L P ℓ p ω s a n k = 0 ∨ Wv L P ℓ p ω s a n k = 1 := by
  unfold Wv; split_ifs <;> simp
omit hP in
lemma Yv_01 (ω : Tape St A K H) (s s' : St) (k : ℕ) :
    Yv L P ℓ p ω s s' k = 0 ∨ Yv L P ℓ p ω s s' k = 1 := by
  unfold Yv; split_ifs <;> simp
end Ev
lemma arg_bound (μ φ w v y q : ℝ) (hw : w = 0 ∨ w = 1) (hv : v = 0 ∨ v = 1) (hy : y = 0 ∨ y = 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |μ * (w * v * (y - q)) - φ * (w * v)| ≤ |μ| + |φ| := by
  have h1 : |w * v * (y - q)| ≤ 1 := by
    apply abs_prod3_le
    · rcases hw with h | h <;> simp [h]
    · rcases hv with h | h <;> simp [h]
    · rcases hy with h | h <;> simp [h] <;> rw [abs_le] <;> constructor <;> linarith
  have h2 : |w * v| ≤ 1 := by
    rcases hw with h | h <;> rcases hv with h' | h' <;> simp [h, h']
  calc |μ * (w * v * (y - q)) - φ * (w * v)| ≤ |μ * (w * v * (y - q))| + |φ * (w * v)| :=
        abs_sub _ _
    _ = |μ| * |w * v * (y - q)| + |φ| * |w * v| := by rw [abs_mul μ, abs_mul φ]
    _ ≤ |μ| * 1 + |φ| * 1 := by
        gcongr
    _ = |μ| + |φ| := by ring
open Classical in
theorem event_bound {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (s : St) (a : A) (s' : St) (n : ℕ)
    (hH : L.layer s + 1 < H) (β : ℝ) (hβ : 0 < β) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    tapeMeasure St A K H {ω | Np L P ℓ p ω s a n K = n ∧
        Real.sqrt (2 * n * P s a s' * β) + β <
          σ * (Cp L P ℓ p ω s a s' n K - P s a s' * Np L P ℓ p ω s a n K)}
      ≤ ENNReal.ofReal (Real.exp (-β)) := by
  set μP := tapeMeasure St A K H with hμP
  haveI : IsProbabilityMeasure μP := by rw [hμP]; unfold tapeMeasure; infer_instance
  set q := P s a s' with hq
  have hrow : ∑ s'', P s a s'' = 1 := hP.2.2 s a hH
  have hq0 : 0 ≤ q := hP.1 s a s'
  have hq1 : q ≤ 1 := by
    rw [hq, ← hrow]; exact Finset.single_le_sum (fun i _ => hP.1 s a i) (Finset.mem_univ s')
  obtain ⟨l, hl0, hl1, hlb⟩ := lam_choice ((n : ℝ) * q) β (by positivity) hβ
  set μ := σ * l with hμ
  have hμabs : |μ| = l := by
    rcases hσ with h | h <;> simp [hμ, h, abs_of_nonneg hl0]
  set φ := q * (Real.exp μ - 1 - μ) with hφ
  obtain ⟨hle, hmono, -, -, -⟩ := Infra.tape_measurability (K := K) L P hP ℓ p
  set X : ℕ → Tape St A K H → ℝ := fun k ω => if k < K then
    Real.exp (μ * (Wv L P ℓ p ω s a n k * Vv L P ℓ p ω s a k * (Yv L P ℓ p ω s s' k - q)) -
      φ * (Wv L P ℓ p ω s a n k * Vv L P ℓ p ω s a k)) else 1 with hX
  have hX0 : ∀ k ω, 0 ≤ X k ω := by
    intro k ω; simp only [hX]; split_ifs <;> positivity
  have hXb : ∀ k, ∃ B, ∀ ω, |X k ω| ≤ B := by
    intro k
    refine ⟨Real.exp (|μ| + |φ|), fun ω => ?_⟩
    simp only [hX]
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (arg_bound μ φ _ _ _ q (Wv_01 L P ℓ p ω s a n k)
        (Vv_01 L P ℓ p ω s a k) (Yv_01 L P ℓ p ω s s' k) hq0 hq1)
    · simp only [abs_one]; exact Real.one_le_exp (by positivity)
  have hXm : ∀ k, Measurable[tapeFilt St A K H (k + 1)] (X k) := by
    intro k
    have hW := (meas_W L P hP ℓ p (K := K) s a n k).mono (hmono _ _ (Nat.le_succ k)) le_rfl
    have hV := meas_V L P hP ℓ p (K := K) s a k
    have hY := meas_Y L P hP ℓ p (K := K) s s' k
    simp only [hX]
    split_ifs
    · exact Measurable.exp (((measurable_const.mul ((hW.mul hV).mul (hY.sub measurable_const))).sub
        (measurable_const.mul (hW.mul hV))))
    · exact measurable_const
  have hce : ∀ k, μP[X k | tapeFilt St A K H k] ≤ᵐ[μP] 1 := by
    intro k
    by_cases hk : k < K
    · let f : Tape St A K H → (Fin (L.layer s + 1 + 1) → St × A) → ℝ := fun ω t =>
        Real.exp (μ * (Wv L P ℓ p ω s a n k *
            (if t (Fin.last (L.layer s)).castSucc = (s, a) then (1 : ℝ) else 0) *
            ((if (t (Fin.last (L.layer s + 1))).1 = s' then (1 : ℝ) else 0) - P s a s')) -
          P s a s' * (Real.exp μ - 1 - μ) * (Wv L P ℓ p ω s a n k *
            (if t (Fin.last (L.layer s)).castSucc = (s, a) then (1 : ℝ) else 0)))
      have hW := meas_W L P hP ℓ p (K := K) s a n k
      have hfm : ∀ t, Measurable[tapeFilt St A K H k] (fun ω => f ω t) := by
        intro t
        exact Measurable.exp ((measurable_const.mul ((hW.mul_const _).mul_const _)).sub
          (measurable_const.mul (hW.mul_const _)))
      have hfb : ∃ B : ℝ, ∀ ω t, |f ω t| ≤ B := by
        refine ⟨Real.exp (|μ| + |φ|), fun ω t => ?_⟩
        simp only [f]
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have := arg_bound μ φ (Wv L P ℓ p ω s a n k)
          (if t (Fin.last (L.layer s)).castSucc = (s, a) then (1 : ℝ) else 0)
          (if (t (Fin.last (L.layer s + 1))).1 = s' then (1 : ℝ) else 0) q
          (Wv_01 L P ℓ p ω s a n k) (by split_ifs <;> simp) (by split_ifs <;> simp) hq0 hq1
        refine (le_of_eq ?_).trans ((le_abs_self _).trans this)
        rw [hφ, hq]
      have hcond := Infra.traj_condExp L P hP ℓ p k hk (L.layer s + 1) hH f hfm hfb
      have hXf : X k = fun ω => f ω (fun i => alg1Traj L P ℓ p ω k i) := by
        funext ω
        simp only [hX, f, if_pos hk, Vv, Yv, Fin.coe_castSucc, Fin.val_last, hφ, hq]
      rw [hXf]
      filter_upwards [hcond] with ω hω
      rw [hω]
      exact step_sum_le_one L P hP (alg1Policy L P ℓ p ω k)
        (expPolicy_isPolicy _ _) s a s' hH μ _ (Wv_01 L P ℓ p ω s a n k)
    · have : X k = fun _ => 1 := by funext ω; simp [hX, hk]
      rw [this, condExp_const (hle k)]
      exact Filter.Eventually.of_forall fun ω => le_refl _
  have hint := prod_condExp_le_one μP (tapeFilt St A K H) hle hmono X hX0 hXb hXm hce K
  set Z : Tape St A K H → ℝ := fun ω => ∏ k ∈ Finset.range K, X k ω with hZ
  have hZexp : ∀ ω, Z ω = Real.exp (μ * (Cp L P ℓ p ω s a s' n K - q * Np L P ℓ p ω s a n K) -
      φ * Np L P ℓ p ω s a n K) := by
    intro ω
    simp only [hZ]
    have hk' : ∀ k ∈ Finset.range K, X k ω =
        Real.exp (μ * (Wv L P ℓ p ω s a n k * Vv L P ℓ p ω s a k * (Yv L P ℓ p ω s s' k - q)) -
          φ * (Wv L P ℓ p ω s a n k * Vv L P ℓ p ω s a k)) := fun k hk => by
      simp only [hX, if_pos (Finset.mem_range.mp hk)]
    rw [Finset.prod_congr rfl hk', ← Real.exp_sum]
    congr 1
    simp only [Cp, Np, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hsub : {ω | Np L P ℓ p ω s a n K = n ∧
        Real.sqrt (2 * n * P s a s' * β) + β <
          σ * (Cp L P ℓ p ω s a s' n K - P s a s' * Np L P ℓ p ω s a n K)} ⊆
      {ω | Real.exp β ≤ Z ω} := by
    intro ω ⟨hN, hS⟩
    simp only [Set.mem_setOf_eq, hZexp ω]
    apply Real.exp_le_exp.mpr
    rw [hN]
    rw [← hq, hN] at hS
    have hψ : Real.exp μ - 1 - μ ≤ l ^ 2 / 2 + 2 / 9 * l ^ 3 := by
      have := psi_bound μ (by rw [hμabs]; exact hl1)
      rw [hμabs] at this
      have hμ2 : μ ^ 2 = l ^ 2 := by rw [← sq_abs, hμabs]
      linarith
    have hφle : φ * n ≤ n * q * (l ^ 2 / 2 + 2 / 9 * l ^ 3) := by
      rw [hφ]; have : 0 ≤ (n : ℝ) * q := by positivity
      nlinarith
    have hσS : μ * (Cp L P ℓ p ω s a s' n K - q * n) ≥
        l * (Real.sqrt (2 * n * q * β) + β) := by
      rw [hμ]
      have : σ * l * (Cp L P ℓ p ω s a s' n K - q * n) =
          l * (σ * (Cp L P ℓ p ω s a s' n K - q * n)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hS.le hl0
    have hsq : Real.sqrt (2 * ((n : ℝ) * q) * β) = Real.sqrt (2 * n * q * β) := by ring_nf
    rw [hsq] at hlb
    linarith
  have hZm : Measurable Z := by
    apply Finset.measurable_prod
    intro k _
    exact (hXm k).mono (hle _) le_rfl
  have hZi : Integrable Z μP := by
    obtain ⟨B, hB⟩ := prod_bdd X hXb K
    exact Integrable.of_bound hZm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hB ω)
  have hZ0 : 0 ≤ᵐ[μP] Z :=
    Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun k _ => hX0 k ω
  have hmk := mul_meas_ge_le_integral_of_nonneg hZ0 hZi (Real.exp β)
  have hreal : μP.real {ω | Real.exp β ≤ Z ω} ≤ Real.exp (-β) := by
    have h1 : Real.exp β * μP.real {ω | Real.exp β ≤ Z ω} ≤ 1 := hmk.trans hint
    have hpos := Real.exp_pos β
    have : Real.exp (-β) = 1 / Real.exp β := by rw [Real.exp_neg]; ring
    rw [this, le_div_iff₀ hpos]; linarith
  calc μP _ ≤ μP {ω | Real.exp β ≤ Z ω} := measure_mono hsub
    _ = ENNReal.ofReal (μP.real {ω | Real.exp β ≤ Z ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-β)) := ENNReal.ofReal_le_ofReal hreal
end A1Aux
namespace A1Aux
open IntroDelayAMDP MeasureTheory
theorem goodEvent_meas {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (j : ℕ) :
    MeasurableSet[tapeFilt St A K H j] (goodEvent K L P ℓ p j) := by
  obtain ⟨-, hmono, hfac, -, -⟩ := Infra.tape_measurability (K := K) L P hP ℓ p
  unfold goodEvent
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun j' => ?_
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun hj' => ?_
  obtain ⟨D, hD, d, Φ, hfib, hrun⟩ := hfac j'
  have : {ω : Tape St A K H | P ∈ alg1Conf L P ℓ p ω j'} =
      ⋃ x ∈ {x : D | P ∈ confSet L p.beta (Φ x).obs}, {ω | d ω = x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, alg1Conf, hrun ω]
    constructor
    · intro h; exact ⟨d ω, h, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => hmono j' j hj' _ (hfib x)
theorem cover_sub_good {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (j : ℕ) :
    coverEvent K L P ℓ p j ⊆ goodEvent K L P ℓ p j := by
  intro ω hω j' hj'
  exact ⟨hP, fun s a _ => hω j' hj' s a⟩
open Classical in
theorem cover_compl_sub {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ)
    (hP0 : ∀ s a s', 0 ≤ P s a s') (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (hβ : 0 ≤ p.beta) :
    (coverEvent K L P ℓ p (K - 1))ᶜ ⊆
      ⋃ x : St × A × St, ⋃ n ∈ Finset.Icc 1 K,
        {ω | L.layer x.1 + 1 < H ∧ Np L P ℓ p ω x.1 x.2.1 n K = n ∧
          Real.sqrt (2 * n * P x.1 x.2.1 x.2.2 * p.beta) + p.beta <
            |Cp L P ℓ p ω x.1 x.2.1 x.2.2 n K - P x.1 x.2.1 x.2.2 * Np L P ℓ p ω x.1 x.2.1 n K|} := by
  intro ω hω
  simp only [coverEvent, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hω
  obtain ⟨j', hj', s, a, hc⟩ := hω
  simp only [pairConstr, not_forall] at hc
  obtain ⟨s', hs', n, hn1, hnl, hviol⟩ := hc
  have hH : L.layer s + 1 < H := by rw [← hs']; exact L.layer_lt s'
  obtain ⟨hlen, hcnt, hmin⟩ := obs_struct L P ℓ p ω s a s' n hH j'
  have hnN : (n : ℝ) ≤ Nv L P ℓ p ω s a j' := by rw [← hlen]; exact_mod_cast hnl
  have hj'K : j' ≤ K := by omega
  obtain ⟨hNp, hCp⟩ := frozen L P ℓ p ω s a s' n j' K hj'K hnN
  have hNpj : Np L P ℓ p ω s a n j' = n := by rw [← hmin, min_eq_right hnl]
  have hnK : n ≤ K := by
    have h1 := Nv_le L P ℓ p ω s a j'
    have : (n : ℝ) ≤ j' := hnN.trans h1
    have : n ≤ j' := by exact_mod_cast this
    omega
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, Finset.mem_Icc]
  refine ⟨(s, a, s'), n, ⟨hn1, hnK⟩, hH, by rw [hNp, hNpj], ?_⟩
  simp only
  rw [hNp, hNpj, hCp]
  by_contra hle
  push Not at hle
  apply hviol
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc0 : (0 : ℝ) ≤ Cp L P ℓ p ω s a s' n j' := by rw [← hcnt]; positivity
  unfold empDist
  rw [hcnt]
  exact conversion n (P s a s') p.beta (Cp L P ℓ p ω s a s' n j') hn0 (hP0 s a s') hβ hc0 hle
open Classical in
theorem bad_bound {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (hβ : 0 < p.beta) (x : St × A × St) (n : ℕ) :
    tapeMeasure St A K H
        {ω | L.layer x.1 + 1 < H ∧ Np L P ℓ p ω x.1 x.2.1 n K = n ∧
          Real.sqrt (2 * n * P x.1 x.2.1 x.2.2 * p.beta) + p.beta <
            |Cp L P ℓ p ω x.1 x.2.1 x.2.2 n K - P x.1 x.2.1 x.2.2 * Np L P ℓ p ω x.1 x.2.1 n K|}
      ≤ ENNReal.ofReal (2 * Real.exp (-p.beta)) := by
  obtain ⟨s, a, s'⟩ := x
  by_cases hH : L.layer s + 1 < H
  · have hsub : {ω : Tape St A K H | L.layer s + 1 < H ∧ Np L P ℓ p ω s a n K = n ∧
          Real.sqrt (2 * n * P s a s' * p.beta) + p.beta <
            |Cp L P ℓ p ω s a s' n K - P s a s' * Np L P ℓ p ω s a n K|} ⊆
        {ω : Tape St A K H | Np L P ℓ p ω s a n K = n ∧ Real.sqrt (2 * n * P s a s' * p.beta) + p.beta <
            1 * (Cp L P ℓ p ω s a s' n K - P s a s' * Np L P ℓ p ω s a n K)} ∪
        {ω : Tape St A K H | Np L P ℓ p ω s a n K = n ∧ Real.sqrt (2 * n * P s a s' * p.beta) + p.beta <
            (-1) * (Cp L P ℓ p ω s a s' n K - P s a s' * Np L P ℓ p ω s a n K)} := by
      intro ω ⟨_, hN, hS⟩
      rcases lt_abs.mp hS with h | h
      · left; exact ⟨hN, by linarith⟩
      · right; exact ⟨hN, by linarith⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-p.beta)) + ENNReal.ofReal (Real.exp (-p.beta)) :=
          add_le_add (event_bound L P hP ℓ p s a s' n hH p.beta hβ 1 (Or.inl rfl))
            (event_bound L P hP ℓ p s a s' n hH p.beta hβ (-1) (Or.inr rfl))
      _ = ENNReal.ofReal (2 * Real.exp (-p.beta)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf
  · have : {ω : Tape St A K H | L.layer s + 1 < H ∧ Np L P ℓ p ω s a n K = n ∧
          Real.sqrt (2 * n * P s a s' * p.beta) + p.beta <
            |Cp L P ℓ p ω s a s' n K - P s a s' * Np L P ℓ p ω s a n K|} = ∅ := by
      ext ω; simp [hH]
    simp only at this ⊢
    rw [this, measure_empty]; exact zero_le
theorem main_A1 :
    ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ C : ℝ, let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      (∀ j < K, MeasurableSet[tapeFilt St A K H j] (goodEvent K L P ℓ p j)) ∧
        tapeMeasure St A K H (goodEvent K L P ℓ p (K - 1))ᶜ ≤ ENNReal.ofReal (δ / 4) ∧
        tapeMeasure St A K H (coverEvent K L P ℓ p (K - 1))ᶜ ≤ ENNReal.ofReal (δ / 4) := by
  intro St A _ _ _ _ H K L P hP ℓ _ δ hδ hδ1 hK C p
  have hS : (1 : ℝ) ≤ Fintype.card St := by
    have : 0 < Fintype.card St := Fintype.card_pos_iff.mpr ⟨L.s0⟩
    exact_mod_cast this
  have hA : (1 : ℝ) ≤ Fintype.card A := by
    have : 0 < Fintype.card A := Fintype.card_pos
    exact_mod_cast this
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set S : ℝ := (Fintype.card St : ℝ) with hSdef
  set Aa : ℝ := (Fintype.card A : ℝ) with hAdef
  have hβdef : p.beta = Real.log (16 * S ^ 2 * Aa * K / δ) := rfl
  have harg : 1 < 16 * S ^ 2 * Aa * K / δ := by
    rw [lt_div_iff₀ hδ]
    have : 1 ≤ S ^ 2 * Aa * K := by
      have h1 : 1 ≤ S ^ 2 := by nlinarith
      have h2 : 1 ≤ S ^ 2 * Aa := by nlinarith
      nlinarith
    nlinarith
  have hβpos : 0 < p.beta := by rw [hβdef]; exact Real.log_pos harg
  have hexp : Real.exp (-p.beta) = δ / (16 * S ^ 2 * Aa * K) := by
    rw [Real.exp_neg, hβdef, Real.exp_log (by linarith)]
    field_simp
  have hcov : tapeMeasure St A K H (coverEvent K L P ℓ p (K - 1))ᶜ ≤ ENNReal.ofReal (δ / 8) := by
    have hc0 : 0 ≤ 2 * Real.exp (-p.beta) := by positivity
    calc _ ≤ _ := measure_mono (cover_compl_sub L P hP.1 ℓ p hβpos.le)
      _ ≤ _ := measure_iUnion_fintype_le _ _
      _ ≤ ∑ x : St × A × St, ∑ n ∈ Finset.Icc 1 K, ENNReal.ofReal (2 * Real.exp (-p.beta)) := by
          apply Finset.sum_le_sum; intro x _
          refine (measure_biUnion_finset_le _ _).trans ?_
          apply Finset.sum_le_sum; intro n _
          exact bad_bound L P hP ℓ p hβpos x n
      _ = ENNReal.ofReal (∑ x : St × A × St, ∑ n ∈ Finset.Icc 1 K, 2 * Real.exp (-p.beta)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun n _ => hc0)]
          apply Finset.sum_congr rfl; intro x _
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => hc0)]
      _ ≤ ENNReal.ofReal (δ / 8) := by
          apply ENNReal.ofReal_le_ofReal
          simp only [Finset.sum_const, Finset.card_univ, Nat.card_Icc, Fintype.card_prod,
            smul_eq_mul, nsmul_eq_mul]
          rw [hexp]
          push_cast
          rw [← hSdef, ← hAdef]
          apply le_of_eq
          field_simp
          ring
  refine ⟨fun j _ => goodEvent_meas L P hP ℓ p j, ?_, ?_⟩
  · calc _ ≤ tapeMeasure St A K H (coverEvent K L P ℓ p (K - 1))ᶜ :=
          measure_mono (Set.compl_subset_compl.mpr (cover_sub_good L P hP ℓ p (K - 1)))
      _ ≤ _ := hcov.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact hcov.trans (ENNReal.ofReal_le_ofReal (by linarith))
end A1Aux
open IntroDelayAMDP MeasureTheory
theorem solution :
    ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ C : ℝ, let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      (∀ j < K, MeasurableSet[tapeFilt St A K H j] (goodEvent K L P ℓ p j)) ∧
        tapeMeasure St A K H (goodEvent K L P ℓ p (K - 1))ᶜ ≤ ENNReal.ofReal (δ / 4) ∧
        tapeMeasure St A K H (coverEvent K L P ℓ p (K - 1))ᶜ ≤ ENNReal.ofReal (δ / 4) :=
  A1Aux.main_A1
