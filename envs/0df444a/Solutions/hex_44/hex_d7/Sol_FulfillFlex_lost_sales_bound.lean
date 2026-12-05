-- Prove2me | solution 1 for FulfillFlex.lost_sales_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T23:07:51.242991+00:00
-- url     : https://prove2.me/submissions/c216c765-e6cf-4869-bced-20e024dbbbc8

import Mathlib
import Definitions.hex_5c.hex_1a.Def_FulfillFlex_Assumption1
import Definitions.hex_82.hex_47.Def_FulfillFlex_IsDLPOptimal
import Definitions.hex_79.hex_a6.Def_FulfillFlex_meanDemand
import Definitions.hex_7d.hex_b7.Def_FulfillFlex_expectedCost
import Theorems.hex_24.hex_64.Thm_FulfillFlex_lemma_7

open scoped ENNReal
open MeasureTheory ProbabilityTheory FulfillFlex

private lemma expectation_mono {X : Type} (P : PMF X) {g₁ g₂ : X → ℝ≥0∞}
    (h : ∀ x, g₁ x ≤ g₂ x) : expectation P g₁ ≤ expectation P g₂ :=
  ENNReal.tsum_le_tsum fun x => by gcongr; exact h x

private lemma expectation_const {X : Type} (P : PMF X) (C : ℝ≥0∞) :
    expectation P (fun _ => C) = C := by
  unfold expectation
  rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

private lemma expectation_add {X : Type} (P : PMF X) (g₁ g₂ : X → ℝ≥0∞) :
    expectation P (fun x => g₁ x + g₂ x) = expectation P g₁ + expectation P g₂ := by
  unfold expectation
  simp_rw [mul_add]
  exact ENNReal.tsum_add

private lemma expectation_finset_sum {X ι : Type} (P : PMF X) (s : Finset ι)
    (g : ι → X → ℝ≥0∞) :
    expectation P (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expectation P (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [expectation]
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [expectation_add, ih]

private lemma expectation_pure {X : Type} (a : X) (g : X → ℝ≥0∞) :
    expectation (PMF.pure a) g = g a := by
  unfold expectation
  rw [tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro x hx; simp [PMF.pure_apply, hx]

private lemma expectation_bind {X Y : Type} (P : PMF X) (Q : X → PMF Y) (g : Y → ℝ≥0∞) :
    expectation (P.bind Q) g = expectation P (fun x => expectation (Q x) g) := by
  unfold expectation
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  congr 1
  ext x
  rw [ENNReal.tsum_mul_left]

private lemma expectation_map {X Y : Type} (P : PMF X) (φ : X → Y) (g : Y → ℝ≥0∞) :
    expectation (P.map φ) g = expectation P (fun x => g (φ x)) := by
  classical
  unfold expectation
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  have hmul : ∀ y x, (if y = φ x then P x else 0) * g y = if y = φ x then P x * g y else 0 := by
    intro y x; split_ifs <;> simp
  simp_rw [hmul]
  rw [ENNReal.tsum_comm]
  congr 1
  ext x
  rw [tsum_eq_single (φ x)]
  · simp
  · intro y hy; simp [hy]

private lemma pmf_bind_const {X Y : Type} (P : PMF X) (Q : PMF Y) :
    P.bind (fun _ => Q) = Q := by
  ext y
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

private noncomputable def iidList {α : Type} (Q : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => Q.bind fun x => (iidList Q n).map fun xs => x :: xs

private lemma iidList_add {α : Type} (Q : PMF α) (m n : ℕ) :
    (iidList Q m).bind (fun xs => (iidList Q n).map fun ys => xs ++ ys) = iidList Q (m + n) := by
  induction m with
  | zero =>
    simp only [iidList, zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    simp only [iidList, Nat.succ_add]
    rw [PMF.bind_bind]
    congr 1
    funext x
    rw [PMF.bind_map]
    have hmap : ∀ xs : List α,
        ((iidList Q n).map fun ys => (x :: xs) ++ ys) =
        ((iidList Q n).map fun ys => xs ++ ys).map (fun zs => x :: zs) := by
      intro xs
      rw [PMF.map_comp]
      rfl
    change ((iidList Q m).bind fun xs => (iidList Q n).map fun ys => (x :: xs) ++ ys) = _
    simp_rw [hmap]
    rw [← PMF.map_bind, ih]

private lemma iidList_map_drop {α : Type} (Q : PMF α) (k m : ℕ) :
    (iidList Q m).map (List.drop k) = iidList Q (m - k) := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.sub_zero]
    exact PMF.map_id _
  | succ k ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_sub, iidList, PMF.pure_map, List.drop_nil]
    | succ m =>
      simp only [iidList, Nat.succ_sub_succ_eq_sub]
      rw [PMF.map_bind]
      have hinner : ∀ x : α,
          ((iidList Q m).map (fun xs => x :: xs)).map (List.drop (k + 1)) =
          (iidList Q m).map (List.drop k) := by
        intro x
        rw [PMF.map_comp]
        rfl
      simp_rw [hinner, ih m]
      exact pmf_bind_const Q _

private lemma iidList_map_take {α : Type} (Q : PMF α) (n m : ℕ) :
    (iidList Q m).map (List.take n) = iidList Q (min m n) := by
  induction n generalizing m with
  | zero =>
    simp only [Nat.min_zero, iidList]
    ext l
    simp only [PMF.map_apply, List.take_zero, PMF.pure_apply]
    by_cases hl : l = []
    · subst hl
      simp [(iidList Q m).tsum_coe]
    · simp [hl]
  | succ n ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_min, iidList, PMF.pure_map, List.take_nil]
    | succ m =>
      have hmin : min (m + 1) (n + 1) = min m n + 1 := by omega
      rw [hmin]
      simp only [iidList]
      rw [PMF.map_bind]
      congr 1
      funext x
      rw [PMF.map_comp]
      have hcomp : List.take (n + 1) ∘ (fun xs : List α => x :: xs) =
          (fun ys => x :: ys) ∘ List.take n := rfl
      rw [hcomp, ← PMF.map_comp, ih m]

private lemma lintegral_pmf_toMeasure {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂p.toMeasure = ∑' a, p a * f a := by
  rw [lintegral_countable' f]
  congr 1
  ext a
  rw [PMF.toMeasure_apply_singleton p a (MeasurableSet.singleton _), mul_comm]

private lemma expectation_iidList_eq_lintegral_pi {α : Type} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (Q : PMF α) (T : ℕ) (F : List α → ℝ≥0∞) :
    expectation (iidList Q T) F =
      ∫⁻ x : Fin T → α, F (List.ofFn x) ∂(Measure.pi fun _ : Fin T => Q.toMeasure) := by
  induction T generalizing F with
  | zero =>
    simp only [iidList, expectation_pure]
    have hconst : (fun x : Fin 0 → α => F (List.ofFn x)) = fun _ => F [] := by
      ext x; simp
    rw [hconst, lintegral_const, measure_univ, mul_one]
  | succ T ih =>
    simp only [iidList]
    rw [expectation_bind]
    have hinner : ∀ a : α,
        expectation ((iidList Q T).map fun xs => a :: xs) F =
          ∫⁻ y : Fin T → α, F (a :: List.ofFn y) ∂(Measure.pi fun _ : Fin T => Q.toMeasure) := by
      intro a
      rw [expectation_map, ih (fun xs => F (a :: xs))]
    simp_rw [hinner]
    have hQ : expectation Q (fun a => ∫⁻ y : Fin T → α, F (a :: List.ofFn y)
          ∂(Measure.pi fun _ : Fin T => Q.toMeasure)) =
        ∫⁻ a, (∫⁻ y : Fin T → α, F (a :: List.ofFn y)
          ∂(Measure.pi fun _ : Fin T => Q.toMeasure)) ∂Q.toMeasure := by
      rw [lintegral_pmf_toMeasure]
      rfl
    rw [hQ]
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (T + 1) => Q.toMeasure) (0 : Fin (T + 1))
    let G : α × (Fin T → α) → ℝ≥0∞ := fun p => F (p.1 :: List.ofFn p.2)
    have hG_meas : Measurable G := measurable_of_countable G
    have hprod : (∫⁻ a, (∫⁻ y : Fin T → α, F (a :: List.ofFn y)
          ∂(Measure.pi fun _ : Fin T => Q.toMeasure)) ∂Q.toMeasure) =
        ∫⁻ p, G p ∂(Q.toMeasure.prod (Measure.pi fun _ : Fin T => Q.toMeasure)) :=
      (lintegral_prod G hG_meas.aemeasurable).symm
    rw [hprod, ← hmp.lintegral_comp hG_meas]
    congr 1
    ext x
    simp only [G, MeasurableEquiv.piFinSuccAbove_apply, List.ofFn_succ]
    rfl

private lemma expectation_iidList_eq_lintegral_infinitePi {α : Type} [Countable α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (Q : PMF α) (T : ℕ) (F : List α → ℝ≥0∞) :
    expectation (iidList Q T) F =
      ∫⁻ ω : ℕ → α, F (List.ofFn fun i : Fin T => ω i)
        ∂(Measure.infinitePi fun _ : ℕ => Q.toMeasure) := by
  rw [expectation_iidList_eq_lintegral_pi]
  let e : ↑(Finset.range T) ≃ Fin T :=
    { toFun := fun i => ⟨i.1, Finset.mem_range.mp i.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun i => by ext; rfl }
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin T => α) e)
      (Measure.pi fun _ : ↑(Finset.range T) => Q.toMeasure)
      (Measure.pi fun _ : Fin T => Q.toMeasure) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin T => Q.toMeasure) e
  let φ : (↑(Finset.range T) → α) → ℝ≥0∞ :=
    fun y => F (List.ofFn (MeasurableEquiv.piCongrLeft (fun _ : Fin T => α) e y))
  have h1 : (∫⁻ x : Fin T → α, F (List.ofFn x) ∂(Measure.pi fun _ : Fin T => Q.toMeasure)) =
      ∫⁻ y : ↑(Finset.range T) → α, φ y
        ∂(Measure.pi fun _ : ↑(Finset.range T) => Q.toMeasure) :=
    (hmp.lintegral_comp (measurable_of_countable _)).symm
  have h2 := MeasureTheory.lintegral_restrict_infinitePi (s := Finset.range T)
    (μ := fun _ : ℕ => Q.toMeasure) (f := φ) (measurable_of_countable φ)
  rw [h1, ← h2]
  rfl

private lemma iid_pmf_pos_dev_bound {α : Type} [Countable α] (Q : PMF α) (g : α → ℝ)
    (hg_nn : ∀ a, 0 ≤ g a)
    (hg2 : ∑' a, Q a * ENNReal.ofReal (g a ^ 2) ≠ ⊤)
    (T : ℕ) :
    let μ := (∑' a, Q a * ENNReal.ofReal (g a)).toReal
    let m2 := (∑' a, Q a * ENNReal.ofReal (g a ^ 2)).toReal
    expectation (iidList Q T)
        (fun xs => ENNReal.ofReal (max ((xs.map g).sum - (T : ℝ) * μ) 0)) ≤
      ENNReal.ofReal (1 / 2 * √(T : ℝ) * √m2) := by
  intro μ m2
  let _mα : MeasurableSpace α := ⊤
  have _dα : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => Q.toMeasure
  let X : ℕ → (ℕ → α) → ℝ := fun i ω => g (ω i)
  have hg_meas : Measurable g := Measurable.of_discrete
  have hX0_meas : Measurable (X 0) := hg_meas.comp (measurable_pi_apply 0)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ => g) (fun _ => hg_meas)
  have heval : ∀ i : ℕ, P.map (fun ω => ω i) = Q.toMeasure := fun i =>
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => Q.toMeasure) i
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := by
    intro i
    refine ⟨(hg_meas.comp (measurable_pi_apply i)).aemeasurable,
            hX0_meas.aemeasurable, ?_⟩
    have hm1 : P.map (X i) = Q.toMeasure.map g := by
      change P.map (g ∘ fun ω => ω i) = Q.toMeasure.map g
      rw [← Measure.map_map hg_meas (measurable_pi_apply i), heval i]
    have hm0 : P.map (X 0) = Q.toMeasure.map g := by
      change P.map (g ∘ fun ω => ω 0) = Q.toMeasure.map g
      rw [← Measure.map_map hg_meas (measurable_pi_apply 0), heval 0]
    rw [hm1, hm0]
  have hsq_lintegral : ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ 2) ∂P =
      ∑' a, Q a * ENNReal.ofReal (g a ^ 2) := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (g (ω 0) ^ 2) ∂P) =
        ∫⁻ a, ENNReal.ofReal (g a ^ 2) ∂(P.map fun ω => ω 0) :=
      (lintegral_map (ENNReal.measurable_ofReal.comp (hg_meas.pow_const 2))
        (measurable_pi_apply 0)).symm
    rw [h1, heval 0, lintegral_pmf_toMeasure]
  have hL2 : MemLp (X 0) 2 P := by
    rw [memLp_two_iff_integrable_sq hX0_meas.aestronglyMeasurable]
    refine ⟨(hX0_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => sq_nonneg (X 0 ω))]
    rw [hsq_lintegral]
    exact lt_top_iff_ne_top.mpr hg2
  have hmean : ∫ ω, X 0 ω ∂P = μ := by
    have hint : Integrable (X 0) P := hL2.integrable one_le_two
    have hnn : 0 ≤ᵐ[P] X 0 := Filter.Eventually.of_forall fun ω => hg_nn (ω 0)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
    have h1 : (∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P) =
        ∫⁻ a, ENNReal.ofReal (g a) ∂(P.map fun ω => ω 0) :=
      (lintegral_map (ENNReal.measurable_ofReal.comp hg_meas) (measurable_pi_apply 0)).symm
    rw [h1, heval 0, lintegral_pmf_toMeasure]
  have hvar_le : Var[X 0; P] ≤ m2 := by
    rw [variance_eq_sub hL2]
    have hsq_int : ∫ ω, X 0 ω ^ 2 ∂P = m2 := by
      have hint2 : Integrable (fun ω => X 0 ω ^ 2) P :=
        (memLp_two_iff_integrable_sq (hg_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable).mp hL2
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
          hint2.aestronglyMeasurable, hsq_lintegral]
    simp only [Pi.pow_apply]
    rw [hsq_int]
    linarith [sq_nonneg (∫ ω, X 0 ω ∂P)]
  obtain ⟨hint_pos, hlem7⟩ := lemma_7 X hindep hident hL2 T
  rw [hmean] at hint_pos hlem7
  rw [expectation_iidList_eq_lintegral_infinitePi]
  have hsum_eq : ∀ ω : ℕ → α,
      ((List.ofFn fun i : Fin T => ω i).map g).sum = ∑ i ∈ Finset.range T, X i ω := by
    intro ω
    rw [List.map_ofFn, List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun i => X i ω) T
  simp_rw [hsum_eq]
  have hofReal_int : ∫⁻ ω, ENNReal.ofReal (max (∑ i ∈ Finset.range T, X i ω - (T : ℝ) * μ) 0) ∂P =
      ENNReal.ofReal (∫ ω, max (∑ i ∈ Finset.range T, X i ω - (T : ℝ) * μ) 0 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint_pos
      (Filter.Eventually.of_forall fun _ => le_max_right _ _)).symm
  rw [hofReal_int]
  apply ENNReal.ofReal_le_ofReal
  have hsqrt_le : √(Var[X 0; P]) ≤ √m2 := Real.sqrt_le_sqrt hvar_le
  have hcoef_nn : 0 ≤ 1 / 2 * √(T : ℝ) := by positivity
  exact le_trans hlem7 (mul_le_mul_of_nonneg_left hsqrt_le hcoef_nn)

private def arrivalsCount {N : ℕ} (j : DC N) (w : List (DC N × Bool)) : ℕ :=
  w.countP (fun a => decide (a.1 = j))

private def coinsAt {N : ℕ} (j : DC N) (w : List (DC N × Bool)) : List Bool :=
  (w.filter (fun a => decide (a.1 = j))).map Prod.snd

private lemma coinsAt_length {N : ℕ} (j : DC N) (w : List (DC N × Bool)) :
    (coinsAt j w).length = arrivalsCount j w := by
  simp [coinsAt, arrivalsCount, List.countP_eq_length_filter]

private lemma coinsAt_append {N : ℕ} (j : DC N) (w₁ w₂ : List (DC N × Bool)) :
    coinsAt j (w₁ ++ w₂) = coinsAt j w₁ ++ coinsAt j w₂ := by
  simp [coinsAt, List.filter_append, List.map_append]

private lemma arrivalsCount_append {N : ℕ} (j : DC N) (w₁ w₂ : List (DC N × Bool)) :
    arrivalsCount j (w₁ ++ w₂) = arrivalsCount j w₁ + arrivalsCount j w₂ := by
  simp [arrivalsCount, List.countP_append]

private lemma attachCoins_map_coinsAt {N : ℕ} (α : DC N → unitInterval) (j : DC N)
    (l : List (DC N)) :
    (attachCoins α l).map (coinsAt j) = iidList (abandonCoin (α j)) (l.count j) := by
  induction l with
  | nil =>
    simp only [attachCoins, List.count_nil, iidList, PMF.pure_map, coinsAt, List.filter_nil,
      List.map_nil]
  | cons k l' ih =>
    simp only [attachCoins]
    rw [PMF.map_bind]
    by_cases hkj : k = j
    · subst hkj
      have hcnt : (k :: l').count k = l'.count k + 1 := by simp
      rw [hcnt]
      simp only [iidList]
      congr 1
      funext b
      rw [PMF.map_comp]
      have hcomp : coinsAt k ∘ (fun w => (k, b) :: w) = (fun bs => b :: bs) ∘ coinsAt k := by
        ext w; simp [coinsAt]
      rw [hcomp, ← PMF.map_comp, ih]
    · have hcnt : (k :: l').count j = l'.count j := by simp [hkj]
      rw [hcnt]
      have hinner : ∀ b : Bool,
          ((attachCoins α l').map fun w => (k, b) :: w).map (coinsAt j) =
          (attachCoins α l').map (coinsAt j) := by
        intro b
        rw [PMF.map_comp]
        have hcomp : coinsAt j ∘ (fun w => (k, b) :: w) = coinsAt j := by
          ext w; simp [coinsAt, hkj]
        rw [hcomp]
      simp_rw [hinner, ih]
      exact pmf_bind_const _ _

private lemma count_arrivalsOf {N : ℕ} (d : DC N → ℕ) (j : DC N) :
    (arrivalsOf d).count j = d j := by
  unfold arrivalsOf
  rw [List.count_flatMap]
  have hsum : ((List.finRange (N + 1)).map fun k => (List.replicate (d k) k).count j).sum =
      ∑ k : DC N, (List.replicate (d k) k).count j := by
    rw [← List.sum_toFinset _ (List.nodup_finRange (N + 1))]
    congr 1; ext k; simp
  dsimp only [Function.comp_def]
  rw [hsum]
  have hterm : ∀ k : DC N, (List.replicate (d k) k).count j = if k = j then d k else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [List.count_replicate, Ne.symm hkj]
  simp_rw [hterm]
  simp

private lemma dayLaw_map_coinsAt {N : ℕ} (ν : PMF (DC N → ℕ)) (α : DC N → unitInterval) (j : DC N) :
    (dayLaw ν α).map (coinsAt j) = ν.bind fun d => iidList (abandonCoin (α j)) (d j) := by
  unfold dayLaw
  rw [PMF.map_bind]
  congr 1
  funext d
  rw [PMF.map_bind]
  simp_rw [attachCoins_map_coinsAt]
  unfold shuffle
  rw [PMF.bind_map]
  have hperm : ∀ σ : Equiv.Perm (Fin (arrivalsOf d).length),
      (List.ofFn fun i => (arrivalsOf d).get (σ i)).count j = d j := by
    intro σ
    have h1 : (List.ofFn fun i => (arrivalsOf d).get (σ i)).Perm
        (List.ofFn fun i => (arrivalsOf d).get i) :=
      Equiv.Perm.ofFn_comp_perm σ (fun i => (arrivalsOf d).get i)
    rw [List.ofFn_get] at h1
    rw [h1.count_eq j, count_arrivalsOf]
  change (PMF.uniformOfFintype (Equiv.Perm (Fin (arrivalsOf d).length))).bind
    (fun σ => iidList (abandonCoin (α j)) ((List.ofFn fun i => (arrivalsOf d).get (σ i)).count j)) = _
  simp_rw [hperm]
  exact pmf_bind_const _ _

private lemma dayLaw_map_arrivalsCount {N : ℕ} (ν : PMF (DC N → ℕ)) (α : DC N → unitInterval)
    (j : DC N) :
    (dayLaw ν α).map (arrivalsCount j) = ν.map (fun d => d j) := by
  have h1 : arrivalsCount j = List.length ∘ coinsAt j := by
    ext w; exact (coinsAt_length j w).symm
  rw [h1, ← PMF.map_comp, dayLaw_map_coinsAt, PMF.map_bind]
  have hlen : ∀ n : ℕ, (iidList (abandonCoin (α j)) n).map List.length = PMF.pure n := by
    intro n
    induction n with
    | zero =>
      simp only [iidList, PMF.pure_map, List.length_nil]
    | succ n ih =>
      simp only [iidList]
      rw [PMF.map_bind]
      have hstep : ∀ b : Bool,
          ((iidList (abandonCoin (α j)) n).map fun xs => b :: xs).map List.length =
          PMF.pure (n + 1) := by
        intro b
        rw [PMF.map_comp]
        have hcomp : List.length ∘ (fun xs : List Bool => b :: xs) =
            (fun m => m + 1) ∘ List.length := by ext xs; simp
        rw [hcomp, ← PMF.map_comp, ih, PMF.pure_map]
      simp_rw [hstep]
      exact pmf_bind_const _ _
  simp_rw [hlen]
  ext k
  rw [PMF.bind_apply, PMF.map_apply]
  congr 1
  ext d
  simp [PMF.pure_apply]

private lemma horizonLaw_map_arrivalsCount {N : ℕ} (ν : PMF (DC N → ℕ)) (α : DC N → unitInterval)
    (j : DC N) (T : ℕ) :
    (horizonLaw ν α T).map (arrivalsCount j) =
      (iidList ν T).map (fun ds => (ds.map fun d => d j).sum) := by
  induction T with
  | zero =>
    simp only [horizonLaw, iidList, PMF.pure_map, arrivalsCount, List.countP_nil, List.map_nil,
      List.sum_nil]
  | succ T ih =>
    simp only [horizonLaw]
    have hlhs : ((horizonLaw ν α T).bind fun w => (dayLaw ν α).map fun w' => w ++ w').map
          (arrivalsCount j) =
        ((horizonLaw ν α T).map (arrivalsCount j)).bind fun n =>
          ((dayLaw ν α).map (arrivalsCount j)).map fun m => n + m := by
      rw [PMF.map_bind, PMF.bind_map]
      congr 1
      funext w
      change ((dayLaw ν α).map fun w' => w ++ w').map (arrivalsCount j) = _
      rw [PMF.map_comp]
      have hcomp : arrivalsCount j ∘ (fun w' => w ++ w') =
          (fun m => arrivalsCount j w + m) ∘ arrivalsCount j := by
        ext w'; exact arrivalsCount_append j w w'
      rw [hcomp, ← PMF.map_comp]
      rfl
    rw [hlhs, ih, dayLaw_map_arrivalsCount]
    have hrhs : (iidList ν (T + 1)).map (fun ds => (ds.map fun d => d j).sum) =
        ((iidList ν T).map (fun ds => (ds.map fun d => d j).sum)).bind fun n =>
          (ν.map fun d => d j).map fun m => n + m := by
      have hadd := iidList_add ν T 1
      rw [← hadd, PMF.map_bind, PMF.bind_map]
      congr 1
      funext ds
      change ((iidList ν 1).map fun ys => ds ++ ys).map (fun ds' => (ds'.map fun d => d j).sum) = _
      rw [PMF.map_comp]
      have h1 : iidList ν 1 = ν.map fun d => [d] := by
        simp only [iidList, PMF.pure_map]
        ext l
        rw [PMF.bind_apply, PMF.map_apply]
        congr 1; ext d; simp [PMF.pure_apply]
      rw [h1, PMF.map_comp]
      have hcomp : (((fun ds' : List (DC N → ℕ) => (ds'.map fun d => d j).sum) ∘
            (fun ys => ds ++ ys)) ∘ (fun d => [d])) =
          (fun m => (ds.map fun d => d j).sum + m) ∘ (fun d => d j) := by
        funext d; simp [List.map_append, List.sum_append]
      rw [hcomp, ← PMF.map_comp]
      rfl
    rw [hrhs]

private lemma horizonLaw_map_coinsAt {N : ℕ} (ν : PMF (DC N → ℕ)) (α : DC N → unitInterval)
    (j : DC N) (T : ℕ) :
    (horizonLaw ν α T).map (coinsAt j) =
      ((horizonLaw ν α T).map (arrivalsCount j)).bind (iidList (abandonCoin (α j))) := by
  induction T with
  | zero =>
    simp only [horizonLaw, PMF.pure_map, PMF.pure_bind, coinsAt, arrivalsCount,
      List.filter_nil, List.map_nil, List.countP_nil, iidList]
  | succ T ih =>
    have hsplit : (horizonLaw ν α (T + 1)).map (coinsAt j) =
        ((horizonLaw ν α T).map (coinsAt j)).bind fun bs₁ =>
          ((dayLaw ν α).map (coinsAt j)).map fun bs₂ => bs₁ ++ bs₂ := by
      simp only [horizonLaw]
      rw [PMF.map_bind, PMF.bind_map]
      congr 1
      funext w
      change ((dayLaw ν α).map fun w' => w ++ w').map (coinsAt j) = _
      rw [PMF.map_comp]
      have hcomp : coinsAt j ∘ (fun w' => w ++ w') =
          (fun bs₂ => coinsAt j w ++ bs₂) ∘ coinsAt j := by
        funext w'; exact coinsAt_append j w w'
      rw [hcomp, ← PMF.map_comp]
      rfl
    rw [hsplit, ih, dayLaw_map_coinsAt]
    rw [PMF.bind_bind]
    have hinner : ∀ n : ℕ,
        (iidList (abandonCoin (α j)) n).bind (fun bs₁ =>
          (ν.bind fun d => iidList (abandonCoin (α j)) (d j)).map fun bs₂ => bs₁ ++ bs₂) =
        (ν.map fun d => d j).bind fun m => iidList (abandonCoin (α j)) (n + m) := by
      intro n
      have h1 : ∀ bs₁ : List Bool,
          (ν.bind fun d => iidList (abandonCoin (α j)) (d j)).map (fun bs₂ => bs₁ ++ bs₂) =
          ν.bind fun d => (iidList (abandonCoin (α j)) (d j)).map fun bs₂ => bs₁ ++ bs₂ := by
        intro bs₁; rw [PMF.map_bind]
      simp_rw [h1]
      rw [PMF.bind_comm]
      simp_rw [iidList_add]
      rw [PMF.bind_map]
      rfl
    simp_rw [hinner]
    have hcnt_step : (horizonLaw ν α (T + 1)).map (arrivalsCount j) =
        ((horizonLaw ν α T).map (arrivalsCount j)).bind fun n =>
          (ν.map fun d => d j).map fun m => n + m := by
      simp only [horizonLaw]
      rw [PMF.map_bind, PMF.bind_map]
      congr 1
      funext w
      change ((dayLaw ν α).map fun w' => w ++ w').map (arrivalsCount j) = _
      rw [PMF.map_comp]
      have hcomp : arrivalsCount j ∘ (fun w' => w ++ w') =
          (fun m => arrivalsCount j w + m) ∘ arrivalsCount j := by
        ext w'; exact arrivalsCount_append j w w'
      rw [hcomp, ← PMF.map_comp, dayLaw_map_arrivalsCount]
      rfl
    rw [hcnt_step, PMF.bind_bind]
    congr 1
    funext n
    rw [PMF.bind_map, PMF.bind_map, PMF.bind_map]
    rfl

private lemma diag_le_demand_of_optimal {N : ℕ} {A : Set (DC N × DC N)} {c : DC N → DC N → ℝ}
    {p : DC N → ℝ} {α : DC N → unitInterval} {m r : DC N → ℝ}
    (hA1 : Assumption1 A c p) (hm : ∀ j, 0 ≤ m j)
    {f : DC N → DC N → ℝ} {l : DC N → ℝ} (hopt : IsDLPOptimal A c p α m r f l) :
    ∀ j, f j j ≤ m j := by
  intro j₀
  by_contra hlt
  push Not at hlt
  let f' : DC N → DC N → ℝ := fun u v => if u = j₀ ∧ v = j₀ then m j₀ else f u v
  have hzero_spill : ∑ j' ∈ Finset.univ.erase j₀, f j' j₀ = 0 := by
    have hnn : 0 ≤ ∑ j' ∈ Finset.univ.erase j₀, f j' j₀ :=
      Finset.sum_nonneg fun j' _ => hopt.1.flow_nonneg j' j₀
    have hsp := hopt.1.spillover j₀
    have hα : 0 ≤ 1 - (α j₀ : ℝ) := sub_nonneg.mpr (α j₀).2.2
    have hneg : (1 - (α j₀ : ℝ)) * (m j₀ - f j₀ j₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (by linarith)
    linarith
  have hfeas' : DLPFeasible A α m r f' l :=
    { demand := fun j => by
        by_cases hj : j = j₀
        · subst hj
          have hnn : 0 ≤ ∑ u ∈ Finset.univ.erase j, f' u j :=
            Finset.sum_nonneg fun u hu => by
              have hu' : u ≠ j := Finset.ne_of_mem_erase hu
              simp [f', hu', hopt.1.flow_nonneg u j]
          have hsplit : ∑ u, f' u j = f' j j + ∑ u ∈ Finset.univ.erase j, f' u j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
          have hdiag' : f' j j = m j := by simp [f']
          linarith [hopt.1.lost_nonneg j]
        · have heq : ∑ u, f' u j = ∑ u, f u j :=
            Finset.sum_congr rfl fun u _ => by simp [f', hj]
          rw [heq]; exact hopt.1.demand j
      spillover := fun j => by
        by_cases hj : j = j₀
        · subst hj
          have hsp' : ∑ u ∈ Finset.univ.erase j, f' u j = ∑ u ∈ Finset.univ.erase j, f u j :=
            Finset.sum_congr rfl fun u hu => by
              have hu' : u ≠ j := Finset.ne_of_mem_erase hu
              simp [f', hu']
          have hdiag' : f' j j = m j := by simp [f']
          rw [hsp', hzero_spill, hdiag', sub_self, mul_zero]
        · have hsp' : ∑ u ∈ Finset.univ.erase j, f' u j = ∑ u ∈ Finset.univ.erase j, f u j :=
            Finset.sum_congr rfl fun u _ => by simp [f', hj]
          have hdiag' : f' j j = f j j := by simp [f', hj]
          rw [hsp', hdiag']; exact hopt.1.spillover j
      capacity := fun j => by
        have hle : ∑ v, f' j v ≤ ∑ v, f j v := by
          apply Finset.sum_le_sum; intro v _
          by_cases h : j = j₀ ∧ v = j₀
          · rcases h with ⟨rfl, rfl⟩; simp [f', le_of_lt hlt]
          · simp [f', h]
        exact le_trans hle (hopt.1.capacity j)
      link := fun u v huv => by
        by_cases h : u = j₀ ∧ v = j₀
        · rcases h with ⟨hu, hv⟩
          have huv' : (j₀, j₀) ∉ A := by simpa [hu, hv] using huv
          have hf0 : f j₀ j₀ = 0 := hopt.1.link j₀ j₀ huv'
          linarith [hm j₀]
        · simp [f', h, hopt.1.link u v huv]
      flow_nonneg := fun u v => by
        by_cases h : u = j₀ ∧ v = j₀
        · simp [f', h, hm j₀]
        · simp [f', h, hopt.1.flow_nonneg u v]
      lost_nonneg := hopt.1.lost_nonneg }
  have hobj_lt : dlpObjective c p f' l < dlpObjective c p f l := by
    have hdiff : dlpObjective c p f' l - dlpObjective c p f l = c j₀ j₀ * (m j₀ - f j₀ j₀) := by
      unfold dlpObjective
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j,
          (p j * l j + ∑ v, c j v * f' j v) - (p j * l j + ∑ v, c j v * f j v) =
          if j = j₀ then c j₀ j₀ * (m j₀ - f j₀ j₀) else 0 := by
        intro j
        have hsub : (p j * l j + ∑ v, c j v * f' j v) - (p j * l j + ∑ v, c j v * f j v) =
            ∑ v, c j v * (f' j v - f j v) := by
          have : ∑ v, c j v * f' j v - ∑ v, c j v * f j v = ∑ v, c j v * (f' j v - f j v) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
          linarith
        rw [hsub]
        by_cases hj : j = j₀
        · subst hj
          rw [if_pos rfl]
          have : ∑ v, c j v * (f' j v - f j v) =
              ∑ v, if v = j then c j j * (m j - f j j) else 0 := by
            apply Finset.sum_congr rfl; intro v _
            by_cases hv : v = j
            · subst hv; simp [f']
            · simp [f', hv]
          rw [this, Finset.sum_ite_eq' Finset.univ j]; simp
        · rw [if_neg hj]
          exact Finset.sum_eq_zero fun v _ => by simp [f', hj]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j₀]; simp
    have hneg : c j₀ j₀ * (m j₀ - f j₀ j₀) < 0 :=
      mul_neg_of_pos_of_neg (hA1.local_pos j₀) (by linarith)
    linarith
  linarith [hopt.2 f' l hfeas']

private lemma step_monotone {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (s : State N) (a : DC N × Bool) :
    (∀ u, (step A c θ s a).inv u ≤ s.inv u) ∧
    (∀ u, s.localFill u ≤ (step A c θ s a).localFill u) ∧
    (∀ u v, s.spill u v ≤ (step A c θ s a).spill u v) ∧
    (∀ u, s.lost u ≤ (step A c θ s a).lost u) := by
  unfold step
  split_ifs with h1 h2
  · refine ⟨fun u => ?_, fun u => ?_, fun _ _ => le_rfl, fun _ => le_rfl⟩
    · simp only [State.fillLocal]
      by_cases hu : u = a.1 <;> simp [hu]
    · simp only [State.fillLocal]
      by_cases hu : u = a.1 <;> simp [hu]
  · refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun u => ?_⟩
    simp only [State.loseOrder]
    by_cases hu : u = a.1 <;> simp [hu]
  · cases lowestCostSource c a.1 (eligible A θ s a.1) with
    | none =>
      refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun u => ?_⟩
      simp only [State.loseOrder]
      by_cases hu : u = a.1 <;> simp [hu]
    | some k =>
      refine ⟨fun u => ?_, fun _ => le_rfl, fun u v => ?_, fun _ => le_rfl⟩
      · simp only [State.fillSpill]
        by_cases hu : u = k <;> simp [hu]
      · simp only [State.fillSpill]
        by_cases hu : u = k
        · subst hu
          by_cases hv : v = a.1 <;> simp [hv]
        · simp [hu]

private lemma foldl_monotone {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (s : State N) (w : List (DC N × Bool)) :
    (∀ u, (w.foldl (step A c θ) s).inv u ≤ s.inv u) ∧
    (∀ u, s.localFill u ≤ (w.foldl (step A c θ) s).localFill u) ∧
    (∀ u v, s.spill u v ≤ (w.foldl (step A c θ) s).spill u v) ∧
    (∀ u, s.lost u ≤ (w.foldl (step A c θ) s).lost u) := by
  induction w generalizing s with
  | nil => exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl⟩
  | cons a w' ih =>
    rw [List.foldl_cons]
    obtain ⟨hi1, hl1, hs1, hlo1⟩ := step_monotone A c θ s a
    obtain ⟨hi2, hl2, hs2, hlo2⟩ := ih (step A c θ s a)
    exact ⟨fun u => le_trans (hi2 u) (hi1 u),
           fun u => le_trans (hl1 u) (hl2 u),
           fun u v => le_trans (hs1 u v) (hs2 u v),
           fun u => le_trans (hlo1 u) (hlo2 u)⟩

private lemma foldl_local_eq_of_inv_lt_one {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (j : DC N) (s : State N) (hinv : s.inv j < 1)
    (w : List (DC N × Bool)) :
    (w.foldl (step A c θ) s).localFill j = s.localFill j := by
  induction w generalizing s with
  | nil => rfl
  | cons a w' ih =>
    rw [List.foldl_cons]
    have hinv1 : (step A c θ s a).inv j < 1 :=
      lt_of_le_of_lt ((step_monotone A c θ s a).1 j) hinv
    have hloc1 : (step A c θ s a).localFill j = s.localFill j := by
      unfold step
      split_ifs with h1 h2
      · have hne : a.1 ≠ j := fun h => by subst h; linarith
        simp [State.fillLocal, Function.update_of_ne (Ne.symm hne)]
      · rfl
      · cases lowestCostSource c a.1 (eligible A θ s a.1) with
        | none => rfl
        | some _ => rfl
    rw [ih (step A c θ s a) hinv1, hloc1]

private lemma foldl_invariants {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (r : DC N → ℝ) (hθ : ∀ u v, 0 ≤ θ u v) (w : List (DC N × Bool)) :
    let s := run A c θ r w
    (∀ u, s.inv u + (s.localFill u : ℝ) + ∑ v, (s.spill u v : ℝ) = r u) ∧
    (∀ u, s.spill u u = 0) ∧
    (∀ u v, (s.spill u v : ℝ) ≤ θ u v) ∧
    (∀ u, s.localFill u + (∑ k ∈ Finset.univ.erase u, s.spill k u) + s.lost u = arrivalsCount u w) := by
  unfold run
  suffices h : ∀ s : State N,
      (∀ u, s.inv u + (s.localFill u : ℝ) + ∑ v, (s.spill u v : ℝ) = r u) →
      (∀ u, s.spill u u = 0) →
      (∀ u v, (s.spill u v : ℝ) ≤ θ u v) →
      let s' := w.foldl (step A c θ) s
      (∀ u, s'.inv u + (s'.localFill u : ℝ) + ∑ v, (s'.spill u v : ℝ) = r u) ∧
      (∀ u, s'.spill u u = 0) ∧
      (∀ u v, (s'.spill u v : ℝ) ≤ θ u v) ∧
      (∀ u, s'.localFill u + (∑ k ∈ Finset.univ.erase u, s'.spill k u) + s'.lost u =
        s.localFill u + (∑ k ∈ Finset.univ.erase u, s.spill k u) + s.lost u + arrivalsCount u w) by
    have := h (initState r) (fun u => by simp [initState]) (fun _ => rfl)
      (fun u v => by simpa [initState] using hθ u v)
    simpa [initState] using this
  induction w with
  | nil =>
    intro s h1 h2 h3
    exact ⟨h1, h2, h3, fun u => by simp [arrivalsCount]⟩
  | cons a w' ih =>
    intro s h1 h2 h3
    let s₁ := step A c θ s a
    have hstep :
        (∀ u, s₁.inv u + (s₁.localFill u : ℝ) + ∑ v, (s₁.spill u v : ℝ) = r u) ∧
        (∀ u, s₁.spill u u = 0) ∧
        (∀ u v, (s₁.spill u v : ℝ) ≤ θ u v) ∧
        (∀ u, s₁.localFill u + (∑ k ∈ Finset.univ.erase u, s₁.spill k u) + s₁.lost u =
          s.localFill u + (∑ k ∈ Finset.univ.erase u, s.spill k u) + s.lost u +
            if a.1 = u then 1 else 0) := by
      dsimp only [s₁]; unfold step
      split_ifs with ha1 ha2
      · refine ⟨fun u => ?_, h2, h3, fun u => ?_⟩
        · simp only [State.fillLocal]
          by_cases hu : u = a.1
          · subst hu; simp only [Function.update_self, Nat.cast_add, Nat.cast_one]; linarith [h1 a.1]
          · simp only [Function.update_of_ne hu]; exact h1 u
        · simp only [State.fillLocal]
          by_cases hu : a.1 = u
          · subst hu; simp; omega
          · simp [Function.update_of_ne (Ne.symm hu), hu]
      · refine ⟨h1, h2, h3, fun u => ?_⟩
        simp only [State.loseOrder]
        by_cases hu : a.1 = u
        · subst hu; simp; omega
        · simp [Function.update_of_ne (Ne.symm hu), hu]
      · cases hsrc : lowestCostSource c a.1 (eligible A θ s a.1) with
        | none =>
          refine ⟨h1, h2, h3, fun u => ?_⟩
          simp only [State.loseOrder]
          by_cases hu : a.1 = u
          · subst hu; simp; omega
          · simp [Function.update_of_ne (Ne.symm hu), hu]
        | some k =>
          have hk_mem : k ∈ eligible A θ s a.1 := by
            unfold lowestCostSource at hsrc
            split_ifs at hsrc with hne
            · injection hsrc with hk
              rw [← hk]
              exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ hne)
          simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
          refine ⟨fun u => ?_, fun u => ?_, fun u v => ?_, fun u => ?_⟩
          · simp only [State.fillSpill]
            by_cases hu : u = k
            · subst hu
              simp only [Function.update_self]
              have hsum : ∑ v, (Function.update (s.spill u) a.1 (s.spill u a.1 + 1) v : ℝ) =
                  (∑ v, (s.spill u v : ℝ)) + 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.1),
                    ← Finset.add_sum_erase _ (fun v => (s.spill u v : ℝ)) (Finset.mem_univ a.1)]
                have heq : ∑ v ∈ Finset.univ.erase a.1,
                      (Function.update (s.spill u) a.1 (s.spill u a.1 + 1) v : ℝ) =
                    ∑ v ∈ Finset.univ.erase a.1, (s.spill u v : ℝ) :=
                  Finset.sum_congr rfl fun v hv => by
                    simp [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
                rw [heq, Function.update_self, Nat.cast_add, Nat.cast_one]
                ring
              rw [hsum]; linarith [h1 u]
            · simp only [Function.update_of_ne hu]; exact h1 u
          · simp only [State.fillSpill]
            by_cases hu : u = k
            · subst hu
              simp only [Function.update_self, Function.update_of_ne hk_mem.1]
              exact h2 u
            · simp [Function.update_of_ne hu, h2 u]
          · simp only [State.fillSpill]
            by_cases hu : u = k
            · subst hu
              by_cases hv : v = a.1
              · subst hv; simp only [Function.update_self, Nat.cast_add, Nat.cast_one]; exact hk_mem.2.2.2
              · simp [Function.update_of_ne hv, h3 u v]
            · simp [Function.update_of_ne hu, h3 u v]
          · simp only [State.fillSpill]
            by_cases hu : a.1 = u
            · subst hu
              simp only [↓reduceIte]
              have hk_er : k ∈ Finset.univ.erase a.1 := Finset.mem_erase.mpr ⟨hk_mem.1, Finset.mem_univ k⟩
              have hsum : ∑ u' ∈ Finset.univ.erase a.1,
                    Function.update s.spill k (Function.update (s.spill k) a.1 (s.spill k a.1 + 1)) u' a.1 =
                  (∑ u' ∈ Finset.univ.erase a.1, s.spill u' a.1) + 1 := by
                rw [← Finset.add_sum_erase _ _ hk_er,
                    ← Finset.add_sum_erase _ (fun u' => s.spill u' a.1) hk_er]
                have heq : ∑ u' ∈ (Finset.univ.erase a.1).erase k,
                      Function.update s.spill k (Function.update (s.spill k) a.1 (s.spill k a.1 + 1)) u' a.1 =
                    ∑ u' ∈ (Finset.univ.erase a.1).erase k, s.spill u' a.1 :=
                  Finset.sum_congr rfl fun u' hu' => by
                    simp [Function.update_of_ne (Finset.ne_of_mem_erase hu')]
                rw [heq, Function.update_self, Function.update_self]
                omega
              rw [hsum]; omega
            · simp only [hu, ↓reduceIte, add_zero]
              have hsum : ∑ u' ∈ Finset.univ.erase u,
                    Function.update s.spill k (Function.update (s.spill k) a.1 (s.spill k a.1 + 1)) u' u =
                  ∑ u' ∈ Finset.univ.erase u, s.spill u' u := by
                apply Finset.sum_congr rfl; intro u' _
                by_cases hu' : u' = k
                · subst hu'; simp [Function.update_of_ne (Ne.symm hu)]
                · simp [Function.update_of_ne hu']
              rw [hsum]
    obtain ⟨hi', h2', h3', h4'⟩ := ih s₁ hstep.1 hstep.2.1 hstep.2.2.1
    refine ⟨hi', h2', h3', fun u => ?_⟩
    rw [List.foldl_cons, h4' u, hstep.2.2.2 u]
    have hcnt : arrivalsCount u (a :: w') = (if a.1 = u then 1 else 0) + arrivalsCount u w' := by
      by_cases hu : a.1 = u <;> simp [arrivalsCount, hu, add_comm]
    rw [hcnt]; omega

private lemma lost_dichotomy {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (θ : DC N → DC N → ℝ) (j : DC N) (s : State N) (w : List (DC N × Bool)) :
    let s_end := w.foldl (step A c θ) s
    (s_end.inv j < 1 ∧
      ∀ k : DC N, k ≠ j → (k, j) ∈ A → s_end.inv k < 1 ∨ θ k j < (s_end.spill k j : ℝ) + 1) ∨
    (s_end.lost j - s.lost j ≤ ((coinsAt j w).drop (s_end.localFill j - s.localFill j)).count true ∧
      (s.lost j < s_end.lost j → s_end.inv j < 1)) := by
  induction w generalizing s with
  | nil =>
    right
    exact ⟨by simp [coinsAt], fun h => (lt_irrefl _ h).elim⟩
  | cons a w' ih =>
    simp only [List.foldl_cons]
    let s₁ := step A c θ s a
    let s_end := w'.foldl (step A c θ) s₁
    rcases ih s₁ with hstock | ⟨hab, hinv_lost⟩
    · left; exact hstock
    · by_cases haj : a.1 = j
      · rcases a with ⟨j', b⟩
        dsimp only at haj
        subst haj
        by_cases h1 : 1 ≤ s.inv j'
        · right
          have hs₁_eq : s₁ = s.fillLocal j' := by simp [s₁, step, h1]
          have hloc_le : s₁.localFill j' ≤ s_end.localFill j' := (foldl_monotone A c θ s₁ w').2.1 j'
          have hs₁_loc : s₁.localFill j' = s.localFill j' + 1 := by simp [hs₁_eq, State.fillLocal]
          have hs₁_lost : s₁.lost j' = s.lost j' := by simp [hs₁_eq, State.fillLocal]
          have hdrop : (coinsAt j' ((j', b) :: w')).drop (s_end.localFill j' - s.localFill j') =
              (coinsAt j' w').drop (s_end.localFill j' - s₁.localFill j') := by
            have hcoins : coinsAt j' ((j', b) :: w') = b :: coinsAt j' w' := by simp [coinsAt]
            have hsub : s_end.localFill j' - s.localFill j' =
                (s_end.localFill j' - s₁.localFill j') + 1 := by omega
            rw [hcoins, hsub, List.drop_succ_cons]
          rw [hdrop, ← hs₁_lost]
          exact ⟨hab, hinv_lost⟩
        · push Not at h1
          have hinv_end : s_end.inv j' < 1 :=
            lt_of_le_of_lt ((foldl_monotone A c θ s₁ w').1 j')
              (lt_of_le_of_lt ((step_monotone A c θ s (j', b)).1 j') h1)
          have hloc_end : s_end.localFill j' = s.localFill j' := by
            have h1' : s₁.inv j' < 1 := lt_of_le_of_lt ((step_monotone A c θ s (j', b)).1 j') h1
            have hloc1 : s₁.localFill j' = s.localFill j' := by
              dsimp only [s₁]; unfold step
              rw [if_neg (not_le.mpr h1)]
              split_ifs with hb
              · rfl
              · cases lowestCostSource c j' (eligible A θ s j') <;> rfl
            rw [foldl_local_eq_of_inv_lt_one A c θ j' s₁ h1' w', hloc1]
          have hloc_s1 : s₁.localFill j' = s.localFill j' := by
            dsimp only [s₁]; unfold step
            rw [if_neg (not_le.mpr h1)]
            split_ifs with hb
            · rfl
            · cases lowestCostSource c j' (eligible A θ s j') <;> rfl
          cases b with
          | true =>
            right
            have hs₁_eq : s₁ = s.loseOrder j' := by
              simp [s₁, step, not_le.mpr h1]
            have hs₁_lost : s₁.lost j' = s.lost j' + 1 := by simp [hs₁_eq, State.loseOrder]
            have hlost_le : s₁.lost j' ≤ s_end.lost j' := (foldl_monotone A c θ s₁ w').2.2.2 j'
            rw [hloc_end, Nat.sub_self, List.drop_zero]
            rw [hloc_end, hloc_s1, Nat.sub_self, List.drop_zero] at hab
            have hcoins : coinsAt j' ((j', true) :: w') = true :: coinsAt j' w' := by simp [coinsAt]
            rw [hcoins, List.count_cons_self]
            have hab' : s_end.lost j' - s₁.lost j' ≤ (coinsAt j' w').count true := hab
            refine ⟨?_, fun _ => hinv_end⟩
            change s_end.lost j' - s.lost j' ≤ (coinsAt j' w').count true + 1
            omega
          | false =>
            by_cases helig : (eligible A θ s j').Nonempty
            · right
              have hsrc_ne : lowestCostSource c j' (eligible A θ s j') ≠ none := by
                unfold lowestCostSource
                have hmin_ne : ((eligible A θ s j').filter fun k =>
                    ∀ k' ∈ eligible A θ s j', c k j' ≤ c k' j').Nonempty := by
                  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image (eligible A θ s j')
                    (fun k => c k j') helig
                  exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkmin⟩⟩
                simp [hmin_ne]
              cases hsrc : lowestCostSource c j' (eligible A θ s j') with
              | none => exact (hsrc_ne hsrc).elim
              | some k =>
                have hs₁_eq : s₁ = s.fillSpill k j' := by
                  simp [s₁, step, not_le.mpr h1, hsrc]
                have hs₁_lost : s₁.lost j' = s.lost j' := by simp [hs₁_eq, State.fillSpill]
                rw [hloc_end, Nat.sub_self, List.drop_zero]
                rw [hloc_end, hloc_s1, Nat.sub_self, List.drop_zero] at hab
                have hcoins : coinsAt j' ((j', false) :: w') = false :: coinsAt j' w' := by
                  simp [coinsAt]
                rw [hcoins, List.count_cons_of_ne (by decide)]
                rw [hs₁_lost] at hab
                exact ⟨hab, fun _ => hinv_end⟩
            · left
              rw [Finset.not_nonempty_iff_eq_empty] at helig
              refine ⟨hinv_end, fun k hkj hlink => ?_⟩
              have hk_not : k ∉ eligible A θ s j' := by rw [helig]; exact Finset.notMem_empty k
              simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and] at hk_not
              push Not at hk_not
              by_cases hinvk : 1 ≤ s.inv k
              · right
                have hsp_le : s.spill k j' ≤ s_end.spill k j' :=
                  le_trans ((step_monotone A c θ s (j', false)).2.2.1 k j')
                    ((foldl_monotone A c θ s₁ w').2.2.1 k j')
                have hsp_lt : θ k j' < (s.spill k j' : ℝ) + 1 := hk_not hkj hlink hinvk
                have hcast : (s.spill k j' : ℝ) ≤ (s_end.spill k j' : ℝ) := Nat.cast_le.mpr hsp_le
                linarith
              · left
                push Not at hinvk
                have hinvk_le : s_end.inv k ≤ s.inv k :=
                  le_trans ((foldl_monotone A c θ s₁ w').1 k)
                    ((step_monotone A c θ s (j', false)).1 k)
                linarith
      · right
        have hs₁_loc : s₁.localFill j = s.localFill j := by
          dsimp only [s₁]; unfold step
          split_ifs with h1 h2
          · simp [State.fillLocal, Function.update_of_ne (Ne.symm haj)]
          · rfl
          · cases lowestCostSource c a.1 (eligible A θ s a.1) <;> rfl
        have hs₁_lost : s₁.lost j = s.lost j := by
          dsimp only [s₁]; unfold step
          split_ifs with h1 h2
          · rfl
          · simp [State.loseOrder, Function.update_of_ne (Ne.symm haj)]
          · cases lowestCostSource c a.1 (eligible A θ s a.1) with
            | none => simp [State.loseOrder, Function.update_of_ne (Ne.symm haj)]
            | some _ => rfl
        have hcoins : coinsAt j (a :: w') = coinsAt j w' := by simp [coinsAt, haj]
        rw [hcoins, ← hs₁_loc, ← hs₁_lost]
        exact ⟨hab, hinv_lost⟩

private lemma count_drop_mono {α : Type} [BEq α] (x : α) (L : List α) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (L.drop m₂).count x ≤ (L.drop m₁).count x := by
  have hsplit : L.drop m₁ = (L.drop m₁).take (m₂ - m₁) ++ L.drop m₂ := by
    have := (List.take_append_drop (m₂ - m₁) (L.drop m₁)).symm
    rw [List.drop_drop, show m₁ + (m₂ - m₁) = m₂ by omega] at this
    exact this
  rw [hsplit, List.count_append]
  omega

theorem solution {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (p : DC N → ℝ) (α : DC N → unitInterval) (b : DC N → ℝ) (ν : PMF (DC N → ℕ))
    (hdiag : ∀ j, (j, j) ∈ A) (hA1 : Assumption1 A c p) (hb : ∀ j, 0 ≤ b j)
    (hν : FiniteSecondMoment ν) :
    ∃ M : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (f : DC N → DC N → ℝ) (l : DC N → ℝ),
      IsStructuredOptimal A c p α ((T : ℝ) • meanDemand ν) ((T : ℝ) • b) f l →
        ∀ j, expectedLost ν α A c f ((T : ℝ) • b) T j ≤ ENNReal.ofReal (l j + M * √(T : ℝ)) := by
  let μ : DC N → ℝ := meanDemand ν
  have hμ_nn : ∀ k, 0 ≤ μ k := fun _ => ENNReal.toReal_nonneg
  let m2 : DC N → ℝ := fun k => (∑' d, ν d * ((d k : ℝ≥0∞)) ^ 2).toReal
  have hm2_nn : ∀ k, 0 ≤ m2 k := fun _ => ENNReal.toReal_nonneg
  let M : ℝ := (∑ k : DC N, (1 / 2 * √(μ k) + √(m2 k) + 1)) + 2
  refine ⟨M, fun T hT f l hf j => ?_⟩
  let m : DC N → ℝ := (T : ℝ) • μ
  let r : DC N → ℝ := (T : ℝ) • b
  have hm_nn : ∀ k, 0 ≤ m k := fun k => mul_nonneg (Nat.cast_nonneg T) (hμ_nn k)
  have hf_le_m : ∀ k, f k k ≤ m k := diag_le_demand_of_optimal hA1 hm_nn hf.1
  let K : ℕ := Nat.floor (f j j)
  let n : ℕ := Nat.floor (m j - f j j)
  have hK_le : (K : ℝ) ≤ f j j := Nat.floor_le (hf.1.1.flow_nonneg j j)
  have hK_gt : f j j - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (f j j)]
  have hn_le : (n : ℝ) ≤ m j - f j j := Nat.floor_le (by linarith [hf_le_m j])
  have hn_gt : m j - f j j - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (m j - f j j)]
  have hα_l : (n : ℝ) * (α j : ℝ) ≤ l j := by
    have hdem := hf.1.1.demand j
    have hsp := hf.1.1.spillover j
    have hsplit : ∑ k, f k j = f j j + ∑ k ∈ Finset.univ.erase j, f k j :=
      (Finset.add_sum_erase Finset.univ (fun k => f k j) (Finset.mem_univ j)).symm
    have h1 : (α j : ℝ) * (m j - f j j) ≤ l j := by linarith
    have hα_nn : 0 ≤ (α j : ℝ) := (α j).2.1
    nlinarith
  have hpath_bound : ∀ w : List (DC N × Bool),
      ((run A c f r w).lost j : ℝ) ≤
      l j +
        max (((((coinsAt j w).drop K).take n).count true : ℝ) - (n : ℝ) * (α j : ℝ)) 0 +
        (max ((arrivalsCount j w : ℝ) - m j) 0 + 2) +
        ∑ k : DC N, (max ((arrivalsCount k w : ℝ) - m k) 0 + 1) := by
    intro w
    let s := run A c f r w
    obtain ⟨hinv_cons, hsp_diag, hsp_le, hdem_cons⟩ :=
      foldl_invariants A c f r hf.1.1.flow_nonneg w
    have hterm1_nn : 0 ≤ max (((((coinsAt j w).drop K).take n).count true : ℝ) - (n : ℝ) * (α j : ℝ)) 0 :=
      le_max_right _ _
    have hterm2_nn : 0 ≤ max ((arrivalsCount j w : ℝ) - m j) 0 + 2 := by
      linarith [le_max_right ((arrivalsCount j w : ℝ) - m j) 0]
    have hterm3_nn : 0 ≤ ∑ k : DC N, (max ((arrivalsCount k w : ℝ) - m k) 0 + 1) :=
      Finset.sum_nonneg fun k _ => by linarith [le_max_right ((arrivalsCount k w : ℝ) - m k) 0]
    have hloc_lower : s.inv j < 1 → f j j - 1 < (s.localFill j : ℝ) := by
      intro hinv_lt
      have hcap := hf.1.1.capacity j
      have hsum_sp : ∑ v, (s.spill j v : ℝ) ≤ ∑ v ∈ Finset.univ.erase j, f j v := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hsp_diag j, Nat.cast_zero, zero_add]
        exact Finset.sum_le_sum fun v _ => hsp_le j v
      have hf_split : ∑ v, f j v = f j j + ∑ v ∈ Finset.univ.erase j, f j v :=
        (Finset.add_sum_erase Finset.univ (fun v => f j v) (Finset.mem_univ j)).symm
      linarith [hinv_cons j]
    rcases lost_dichotomy A c f j (initState r) w with ⟨hinv_j, hstock⟩ | ⟨hab, hinv_lost⟩
    · have hloc_j : f j j - 1 < (s.localFill j : ℝ) := hloc_lower hinv_j
      have hsp_bound : ∀ k ∈ Finset.univ.erase j,
          f k j - (s.spill k j : ℝ) ≤ max ((arrivalsCount k w : ℝ) - m k) 0 + 1 := by
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        by_cases hfkj : 0 < f k j
        · have hlink : (k, j) ∈ A := by
            by_contra hnot
            linarith [hf.1.1.link k j hnot]
          rcases hstock k hkj hlink with hinv_k | hsp_tight
          · have hfkk : f k k = m k := hf.2.1 k j (Ne.symm hkj) hfkj
            have hcap_k := hf.1.1.capacity k
            have hloc_le_arr : s.localFill k ≤ arrivalsCount k w := by
              have := hdem_cons k; dsimp only [s]; omega
            have hsum_sp_k : ∑ v, (s.spill k v : ℝ) ≤
                (s.spill k j : ℝ) + ∑ v ∈ (Finset.univ.erase k).erase j, f k v := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hsp_diag k, Nat.cast_zero, zero_add]
              have hj_er : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩
              rw [← Finset.add_sum_erase _ _ hj_er]
              gcongr
              exact hsp_le k _
            have hf_split_k : ∑ v, f k v =
                f k k + f k j + ∑ v ∈ (Finset.univ.erase k).erase j, f k v := by
              rw [← Finset.add_sum_erase Finset.univ (fun v => f k v) (Finset.mem_univ k)]
              have hj_er : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩
              rw [← Finset.add_sum_erase (Finset.univ.erase k) (fun v => f k v) hj_er]
              ring
            have hloc_cast : (s.localFill k : ℝ) ≤ (arrivalsCount k w : ℝ) :=
              Nat.cast_le.mpr hloc_le_arr
            have hmax_ge : (arrivalsCount k w : ℝ) - m k ≤ max ((arrivalsCount k w : ℝ) - m k) 0 :=
              le_max_left _ _
            have hinv_k' : s.inv k < 1 := hinv_k
            have hinv_c := hinv_cons k
            change s.inv k + (s.localFill k : ℝ) + ∑ v, (s.spill k v : ℝ) = r k at hinv_c
            linarith
          · have hsp_tight' : f k j < (s.spill k j : ℝ) + 1 := hsp_tight
            linarith [le_max_right ((arrivalsCount k w : ℝ) - m k) 0]
        · push Not at hfkj
          have hsp_nn : (0 : ℝ) ≤ (s.spill k j : ℝ) := Nat.cast_nonneg _
          linarith [le_max_right ((arrivalsCount k w : ℝ) - m k) 0]
      have hsp_sum : (∑ k ∈ Finset.univ.erase j, f k j) -
          (∑ k ∈ Finset.univ.erase j, (s.spill k j : ℝ)) ≤
          ∑ k ∈ Finset.univ.erase j, (max ((arrivalsCount k w : ℝ) - m k) 0 + 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum hsp_bound
      have hdem_j : (s.localFill j : ℝ) + (∑ k ∈ Finset.univ.erase j, (s.spill k j : ℝ)) + (s.lost j : ℝ) =
          (arrivalsCount j w : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) (hdem_cons j)
        push_cast at this
        exact this
      have hdlp_dem := hf.1.1.demand j
      have hdlp_split : ∑ k, f k j = f j j + ∑ k ∈ Finset.univ.erase j, f k j :=
        (Finset.add_sum_erase Finset.univ (fun k => f k j) (Finset.mem_univ j)).symm
      have hsum_all : ∑ k : DC N, (max ((arrivalsCount k w : ℝ) - m k) 0 + 1) =
          (max ((arrivalsCount j w : ℝ) - m j) 0 + 1) +
          ∑ k ∈ Finset.univ.erase j, (max ((arrivalsCount k w : ℝ) - m k) 0 + 1) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hmax_j : (arrivalsCount j w : ℝ) - m j ≤ max ((arrivalsCount j w : ℝ) - m j) 0 :=
        le_max_left _ _
      linarith
    · simp only [initState, Nat.sub_zero] at hab hinv_lost
      change s.lost j ≤ ((coinsAt j w).drop (s.localFill j)).count true at hab
      change 0 < s.lost j → s.inv j < 1 at hinv_lost
      have hlost_le_B : s.lost j ≤ ((coinsAt j w).drop K).count true := by
        by_cases h0 : s.lost j = 0
        · rw [h0]; exact Nat.zero_le _
        · have hpos : 0 < s.lost j := Nat.pos_of_ne_zero h0
          have hinv_lt : s.inv j < 1 := hinv_lost hpos
          have hloc_gt : f j j - 1 < (s.localFill j : ℝ) := hloc_lower hinv_lt
          have hK_le_loc : K ≤ s.localFill j := by
            have hlt : (K : ℝ) < (s.localFill j : ℝ) + 1 := by linarith
            have hlt_nat : K < s.localFill j + 1 := by exact_mod_cast hlt
            omega
          exact le_trans hab (count_drop_mono true (coinsAt j w) hK_le_loc)
      have hsplit_B : ((coinsAt j w).drop K).count true ≤
          (((coinsAt j w).drop K).take n).count true + (arrivalsCount j w - (K + n)) := by
        have h1 : ((coinsAt j w).drop K).count true =
            (((coinsAt j w).drop K).take n).count true + (((coinsAt j w).drop K).drop n).count true := by
          rw [← List.count_append, List.take_append_drop]
        have h2 : (((coinsAt j w).drop K).drop n).count true ≤ (((coinsAt j w).drop K).drop n).length :=
          List.count_le_length
        have h3 : (((coinsAt j w).drop K).drop n).length = arrivalsCount j w - (K + n) := by
          simp only [List.length_drop, coinsAt_length]; omega
        omega
      have htail_le : ((arrivalsCount j w - (K + n) : ℕ) : ℝ) ≤
          max ((arrivalsCount j w : ℝ) - m j) 0 + 2 := by
        by_cases hge : K + n ≤ arrivalsCount j w
        · rw [Nat.cast_sub hge, Nat.cast_add]
          have hmax_j : (arrivalsCount j w : ℝ) - m j ≤ max ((arrivalsCount j w : ℝ) - m j) 0 :=
            le_max_left _ _
          linarith
        · push Not at hge
          have hsub0 : arrivalsCount j w - (K + n) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hge)
          rw [hsub0, Nat.cast_zero]
          linarith [le_max_right ((arrivalsCount j w : ℝ) - m j) 0]
      have hcast_B : (s.lost j : ℝ) ≤
          ((((coinsAt j w).drop K).take n).count true : ℝ) + ((arrivalsCount j w - (K + n) : ℕ) : ℝ) := by
        have h := le_trans hlost_le_B hsplit_B
        exact_mod_cast h
      have hmax_B : ((((coinsAt j w).drop K).take n).count true : ℝ) - (n : ℝ) * (α j : ℝ) ≤
          max (((((coinsAt j w).drop K).take n).count true : ℝ) - (n : ℝ) * (α j : ℝ)) 0 :=
        le_max_left _ _
      linarith
  have hE_arr : ∀ k : DC N,
      expectation (horizonLaw ν α T)
        (fun w => ENNReal.ofReal (max ((arrivalsCount k w : ℝ) - m k) 0)) ≤
      ENNReal.ofReal (1 / 2 * √(T : ℝ) * √(m2 k)) := by
    intro k
    let φ : ℕ → ℝ≥0∞ := fun a => ENNReal.ofReal (max ((a : ℝ) - m k) 0)
    have h1 : expectation (horizonLaw ν α T)
          (fun w => ENNReal.ofReal (max ((arrivalsCount k w : ℝ) - m k) 0)) =
        expectation ((horizonLaw ν α T).map (arrivalsCount k)) φ :=
      (expectation_map (horizonLaw ν α T) (arrivalsCount k) φ).symm
    rw [h1, horizonLaw_map_arrivalsCount, expectation_map]
    have hg_eq : ∀ ds : List (DC N → ℕ),
        φ ((ds.map fun d => d k).sum) =
        ENNReal.ofReal (max ((ds.map fun d => (d k : ℝ)).sum - (T : ℝ) * (∑' d, ν d * ENNReal.ofReal (d k : ℝ)).toReal) 0) := by
      intro ds
      dsimp only [φ, m, Pi.smul_apply, smul_eq_mul, μ, meanDemand]
      congr 2
      have hsum_cast : (((ds.map fun d => d k).sum : ℕ) : ℝ) = (ds.map fun d => (d k : ℝ)).sum := by
        induction ds with
        | nil => simp
        | cons d ds' ih => simp [ih]
      have hμ_eq : (∑' d, ν d * ENNReal.ofReal (d k : ℝ)) = ∑' d, ν d * (d k : ℝ≥0∞) := by
        congr 1; ext d; rw [ENNReal.ofReal_natCast]
      rw [hsum_cast, hμ_eq]
    simp_rw [hg_eq]
    have hg2 : ∑' d, ν d * ENNReal.ofReal ((d k : ℝ) ^ 2) ≠ ⊤ := by
      have heq : (∑' d, ν d * ENNReal.ofReal ((d k : ℝ) ^ 2)) = ∑' d, ν d * ((d k : ℝ≥0∞)) ^ 2 := by
        congr 1; ext d
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [heq]; exact hν k
    have hbound := iid_pmf_pos_dev_bound ν (fun d => (d k : ℝ)) (fun _ => Nat.cast_nonneg _) hg2 T
    have hm2_eq : (∑' d, ν d * ENNReal.ofReal ((d k : ℝ) ^ 2)).toReal = m2 k := by
      dsimp only [m2]
      congr 2; ext d
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rwa [hm2_eq] at hbound
  have hE_coins :
      expectation (horizonLaw ν α T)
        (fun w => ENNReal.ofReal (max (((((coinsAt j w).drop K).take n).count true : ℝ) -
          (n : ℝ) * (α j : ℝ)) 0)) ≤
      ENNReal.ofReal (1 / 2 * √(T : ℝ) * √(μ j)) := by
    let Q := abandonCoin (α j)
    let ψ : List Bool → ℝ≥0∞ := fun cs =>
      ENNReal.ofReal (max ((cs.count true : ℝ) - (n : ℝ) * (α j : ℝ)) 0)
    have h1 : expectation (horizonLaw ν α T)
          (fun w => ENNReal.ofReal (max (((((coinsAt j w).drop K).take n).count true : ℝ) -
            (n : ℝ) * (α j : ℝ)) 0)) =
        expectation ((horizonLaw ν α T).map (coinsAt j)) (fun bs => ψ ((bs.drop K).take n)) :=
      (expectation_map (horizonLaw ν α T) (coinsAt j) (fun bs => ψ ((bs.drop K).take n))).symm
    rw [h1, horizonLaw_map_coinsAt, expectation_bind]
    have hinner : ∀ a : ℕ,
        expectation (iidList Q a) (fun bs => ψ ((bs.drop K).take n)) ≤
        expectation (iidList Q n) ψ := by
      intro a
      have hstep1 : expectation (iidList Q a) (fun bs => ψ ((bs.drop K).take n)) =
          expectation (((iidList Q a).map (List.drop K)).map (List.take n)) ψ := by
        rw [expectation_map, expectation_map]
      rw [hstep1, iidList_map_drop, iidList_map_take]
      let r' := min (a - K) n
      have hr'_le : r' ≤ n := Nat.min_le_right _ _
      have hdecomp : iidList Q n = (iidList Q r').bind fun xs =>
          (iidList Q (n - r')).map fun ys => xs ++ ys := by
        rw [iidList_add, Nat.add_sub_of_le hr'_le]
      rw [hdecomp, expectation_bind]
      apply expectation_mono
      intro xs
      rw [expectation_map]
      have hle_const : ψ xs = expectation (iidList Q (n - r')) (fun _ => ψ xs) :=
        (expectation_const _ _).symm
      rw [hle_const]
      apply expectation_mono
      intro ys
      dsimp only [ψ]
      apply ENNReal.ofReal_le_ofReal
      have hcnt : xs.count true ≤ (xs ++ ys).count true := by
        rw [List.count_append]; omega
      have hcast : (xs.count true : ℝ) ≤ ((xs ++ ys).count true : ℝ) := Nat.cast_le.mpr hcnt
      exact max_le_max_right 0 (by linarith)
    have hstep2 : expectation ((horizonLaw ν α T).map (arrivalsCount j))
          (fun a => expectation (iidList Q a) (fun bs => ψ ((bs.drop K).take n))) ≤
        expectation (iidList Q n) ψ :=
      le_trans (expectation_mono _ hinner) (le_of_eq (expectation_const _ _))
    refine le_trans hstep2 ?_
    let g_coin : Bool → ℝ := fun b => if b then 1 else 0
    have hg_mean : (∑' b, Q b * ENNReal.ofReal (g_coin b)).toReal = (α j : ℝ) := by
      rw [tsum_bool]
      have ht : Q true = ENNReal.ofReal (α j : ℝ) := by
        simp [Q, abandonCoin, PMF.bernoulli_apply, ENNReal.ofReal, Real.toNNReal]
      simp [g_coin, ht, ENNReal.toReal_ofReal (α j).2.1]
    have hg2_val : ∑' b, Q b * ENNReal.ofReal (g_coin b ^ 2) = ENNReal.ofReal (α j : ℝ) := by
      rw [tsum_bool]
      have ht : Q true = ENNReal.ofReal (α j : ℝ) := by
        simp [Q, abandonCoin, PMF.bernoulli_apply, ENNReal.ofReal, Real.toNNReal]
      simp [g_coin, ht]
    have hg2_ne : ∑' b, Q b * ENNReal.ofReal (g_coin b ^ 2) ≠ ⊤ := by
      rw [hg2_val]; exact ENNReal.ofReal_ne_top
    have hpsi_eq : ∀ cs : List Bool,
        ψ cs = ENNReal.ofReal (max ((cs.map g_coin).sum -
          (n : ℝ) * (∑' b, Q b * ENNReal.ofReal (g_coin b)).toReal) 0) := by
      intro cs
      dsimp only [ψ]
      rw [hg_mean]
      congr 2
      have hcnt : (cs.count true : ℝ) = (cs.map g_coin).sum := by
        induction cs with
        | nil => simp
        | cons b cs' ih =>
          cases b
          · simp [g_coin, ih]
          · simp [g_coin, ih, add_comm]
      rw [hcnt]
    change expectation (iidList Q n) (fun cs => ψ cs) ≤ _
    simp_rw [hpsi_eq]
    have hbnd := iid_pmf_pos_dev_bound Q g_coin (fun b => by cases b <;> simp [g_coin]) hg2_ne n
    refine le_trans hbnd (ENNReal.ofReal_le_ofReal ?_)
    have hm2_le1 : (∑' b, Q b * ENNReal.ofReal (g_coin b ^ 2)).toReal ≤ 1 := by
      rw [hg2_val, ENNReal.toReal_ofReal (α j).2.1]
      exact (α j).2.2
    have hsqrt_m2 : √((∑' b, Q b * ENNReal.ofReal (g_coin b ^ 2)).toReal) ≤ 1 := by
      calc √((∑' b, Q b * ENNReal.ofReal (g_coin b ^ 2)).toReal) ≤ √1 := Real.sqrt_le_sqrt hm2_le1
        _ = 1 := Real.sqrt_one
    have hn_le_Tμ : (n : ℝ) ≤ (T : ℝ) * μ j := by
      have : f j j ≥ 0 := hf.1.1.flow_nonneg j j
      dsimp only [m, Pi.smul_apply, smul_eq_mul] at hn_le
      linarith
    have hsqrt_n : √(n : ℝ) ≤ √(T : ℝ) * √(μ j) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg T)]
      exact Real.sqrt_le_sqrt hn_le_Tμ
    have h1 : 1 / 2 * √(n : ℝ) * √((∑' b, Q b * ENNReal.ofReal (g_coin b ^ 2)).toReal) ≤
        1 / 2 * √(n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hsqrt_m2 (by positivity)
    linarith
  unfold expectedLost
  have hstep1 : expectation (horizonLaw ν α T) (fun w => ((run A c f r w).lost j : ℝ≥0∞)) ≤
      expectation (horizonLaw ν α T) (fun w =>
        ENNReal.ofReal (l j) +
        ENNReal.ofReal (max (((((coinsAt j w).drop K).take n).count true : ℝ) - (n : ℝ) * (α j : ℝ)) 0) +
        (ENNReal.ofReal (max ((arrivalsCount j w : ℝ) - m j) 0) + ENNReal.ofReal 2) +
        ∑ k : DC N, (ENNReal.ofReal (max ((arrivalsCount k w : ℝ) - m k) 0) + ENNReal.ofReal 1)) := by
    apply expectation_mono
    intro w
    rw [← ENNReal.ofReal_natCast]
    have hnn1 : 0 ≤ l j := hf.1.1.lost_nonneg j
    have hnn2 : 0 ≤ max (((((coinsAt j w).drop K).take n).count true : ℝ) - (n : ℝ) * (α j : ℝ)) 0 :=
      le_max_right _ _
    have hnn3 : 0 ≤ max ((arrivalsCount j w : ℝ) - m j) 0 := le_max_right _ _
    have hnn4 : ∀ k : DC N, 0 ≤ max ((arrivalsCount k w : ℝ) - m k) 0 + 1 := fun k => by
      linarith [le_max_right ((arrivalsCount k w : ℝ) - m k) 0]
    have hsum_eq : ∑ k : DC N, (ENNReal.ofReal (max ((arrivalsCount k w : ℝ) - m k) 0) + ENNReal.ofReal 1) =
        ENNReal.ofReal (∑ k : DC N, (max ((arrivalsCount k w : ℝ) - m k) 0 + 1)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn4 k)]
      apply Finset.sum_congr rfl; intro k _
      exact (ENNReal.ofReal_add (le_max_right _ _) zero_le_one).symm
    rw [hsum_eq,
        ← ENNReal.ofReal_add hnn3 (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add hnn1 hnn2,
        ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) (by linarith),
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hnn2) (by linarith))
          (Finset.sum_nonneg fun k _ => hnn4 k)]
    exact ENNReal.ofReal_le_ofReal (hpath_bound w)
  refine le_trans hstep1 ?_
  rw [expectation_add, expectation_add, expectation_add,
      expectation_const, expectation_add, expectation_const, expectation_finset_sum]
  have hsum_k : ∑ k : DC N, expectation (horizonLaw ν α T)
        (fun w => ENNReal.ofReal (max ((arrivalsCount k w : ℝ) - m k) 0) + ENNReal.ofReal 1) ≤
      ∑ k : DC N, ENNReal.ofReal (1 / 2 * √(T : ℝ) * √(m2 k) + 1) := by
    apply Finset.sum_le_sum; intro k _
    rw [expectation_add, expectation_const]
    have hnn : 0 ≤ 1 / 2 * √(T : ℝ) * √(m2 k) := by positivity
    rw [ENNReal.ofReal_add hnn zero_le_one]
    gcongr
    exact hE_arr k
  have htot :
      ((ENNReal.ofReal (l j) +
          expectation (horizonLaw ν α T) (fun w =>
            ENNReal.ofReal (max (((((coinsAt j w).drop K).take n).count true : ℝ) - (n : ℝ) * (α j : ℝ)) 0))) +
        ((expectation (horizonLaw ν α T) (fun w =>
            ENNReal.ofReal (max ((arrivalsCount j w : ℝ) - m j) 0))) + ENNReal.ofReal 2)) +
      ∑ k : DC N, expectation (horizonLaw ν α T)
        (fun w => ENNReal.ofReal (max ((arrivalsCount k w : ℝ) - m k) 0) + ENNReal.ofReal 1) ≤
      ((ENNReal.ofReal (l j) + ENNReal.ofReal (1 / 2 * √(T : ℝ) * √(μ j))) +
        (ENNReal.ofReal (1 / 2 * √(T : ℝ) * √(m2 j)) + ENNReal.ofReal 2)) +
      ∑ k : DC N, ENNReal.ofReal (1 / 2 * √(T : ℝ) * √(m2 k) + 1) := by
    gcongr
    exact hE_arr j
  refine le_trans htot ?_
  have hsum_ofReal : ∑ k : DC N, ENNReal.ofReal (1 / 2 * √(T : ℝ) * √(m2 k) + 1) =
      ENNReal.ofReal (∑ k : DC N, (1 / 2 * √(T : ℝ) * √(m2 k) + 1)) :=
    (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
  rw [hsum_ofReal]
  have hnn_a : 0 ≤ l j := hf.1.1.lost_nonneg j
  have hnn_b : 0 ≤ 1 / 2 * √(T : ℝ) * √(μ j) := by positivity
  have hnn_c : 0 ≤ 1 / 2 * √(T : ℝ) * √(m2 j) := by positivity
  have hnn_d : 0 ≤ ∑ k : DC N, (1 / 2 * √(T : ℝ) * √(m2 k) + 1) :=
    Finset.sum_nonneg fun k _ => by positivity
  rw [← ENNReal.ofReal_add hnn_c (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add hnn_a hnn_b,
      ← ENNReal.ofReal_add (add_nonneg hnn_a hnn_b) (by linarith),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn_a hnn_b) (by linarith)) hnn_d]
  apply ENNReal.ofReal_le_ofReal
  have hsqrt_ge1 : 1 ≤ √(T : ℝ) := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(T : ℝ) := Real.sqrt_le_sqrt hT1
  have hj_le_sum : 1 / 2 * √(T : ℝ) * √(μ j) + 1 / 2 * √(T : ℝ) * √(m2 j) ≤
      ∑ k : DC N, (1 / 2 * √(T : ℝ) * √(μ k) + 1 / 2 * √(T : ℝ) * √(m2 k)) :=
    Finset.single_le_sum
      (f := fun k => 1 / 2 * √(T : ℝ) * √(μ k) + 1 / 2 * √(T : ℝ) * √(m2 k))
      (fun k _ => by positivity) (Finset.mem_univ j)
  have hsum_le :
      (∑ k : DC N, (1 / 2 * √(T : ℝ) * √(μ k) + 1 / 2 * √(T : ℝ) * √(m2 k))) +
      (∑ k : DC N, (1 / 2 * √(T : ℝ) * √(m2 k) + 1)) + 2 ≤
      M * √(T : ℝ) := by
    dsimp only [M]
    rw [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    have h1 : ∑ k : DC N, ((1 / 2 * √(T : ℝ) * √(μ k) + 1 / 2 * √(T : ℝ) * √(m2 k)) +
          (1 / 2 * √(T : ℝ) * √(m2 k) + 1)) ≤
        ∑ k : DC N, (1 / 2 * √(μ k) + √(m2 k) + 1) * √(T : ℝ) := by
      apply Finset.sum_le_sum; intro k _
      linarith
    linarith
  linarith
