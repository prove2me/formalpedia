-- Prove2me | solution 1 for SingleSampleCombPI.XOS.observation_2_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:46:42.030591+00:00
-- url     : https://prove2.me/submissions/e3452af9-1251-4e58-a243-6697010bf4c2

import Mathlib
import Definitions.hex_00.hex_ac.Def_SingleSampleCombPI_XOS_Model

open SingleSampleCombPI.XOS

open MeasureTheory

private lemma dom01 {A : Regime} {x : ℝ} (hx : x ∈ A.dom) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | divisible => exact hx

private lemma oneDom (A : Regime) : (1:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]

private lemma splitDom {A : Regime} {c x : ℝ} (hc : c ∈ A.dom) (hx : x ∈ A.dom) :
    min c x ∈ A.dom ∧ c - min c x ∈ A.dom := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num [Regime.dom]
  | divisible =>
    have h := le_min (dom01 hc).1 (dom01 hx).1
    exact ⟨⟨h, (min_le_left _ _).trans (dom01 hc).2⟩,
      ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ h).trans (dom01 hc).2⟩⟩

private lemma pack {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hx : ∀ i, x i ∈ A.dom)
    (s : Finset (Fin n)) (c : ℝ) (hc : c ∈ A.dom) :
    ∃ y : Fin n → ℝ, (∀ i ∈ s, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i ∈ s, y i) ≤ c ∧
      ∀ w : ℝ, (∑ i ∈ s, y i * (if w ≤ p i then 1 else 0)) =
        min c (∑ i ∈ s, x i * (if w ≤ p i then 1 else 0)) := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s p hs
      obtain ⟨hm, hr⟩ := splitDom hc (hx i)
      obtain ⟨z, hz, hsum, heq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) _ hr
      let y := Function.update z i (min c (x i))
      have same (k) (hk : k ∈ s.erase i) : y k = z k :=
        Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      have yi : y i = min c (x i) := Function.update_self _ _ _
      refine ⟨y, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h : k = i
        · subst k; rw [yi]; exact ⟨hm, min_le_right _ _⟩
        · have t := Finset.mem_erase.mpr ⟨h, hk⟩
          rw [same k t]; exact hz k t
      · rw [← Finset.sum_erase_add _ _ hi, yi, Finset.sum_congr rfl same]
        exact le_sub_iff_add_le.mp hsum
      · intro w
        rw [← Finset.sum_erase_add _ (fun k => y k * (if w ≤ p k then 1 else 0)) hi,
          ← Finset.sum_erase_add _ (fun k => x k * (if w ≤ p k then 1 else 0)) hi,
          Finset.sum_congr rfl (show ∀ k ∈ s.erase i, y k * (if w ≤ p k then 1 else 0) =
            z k * (if w ≤ p k then 1 else 0) from fun k hk => by rw [same k hk]), heq, yi]
        let R := ∑ k ∈ s.erase i, x k * (if w ≤ p k then 1 else 0)
        change min (c - min c (x i)) R + _ = min c (R + _)
        split_ifs with h
        · have hn : 0 ≤ R := Finset.sum_nonneg fun k _ =>
            mul_nonneg (dom01 (hx k)).1 (by split <;> norm_num)
          simp only [mul_one, min_def]
          split_ifs <;> linarith
        · have hz' : R = 0 := Finset.sum_eq_zero fun k hk => by
            rw [if_neg (mt (fun h' => h'.trans (hmax k (Finset.mem_of_mem_erase hk))) h), mul_zero]
          simp [hz', min_eq_right (dom01 hc).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, by simp, by simpa using (dom01 hc).1, by simp [min_eq_right (dom01 hc).1]⟩

private noncomputable def mass {n : ℕ} (p x : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑ i, x i * (if w ≤ p i then 1 else 0)

private lemma linearCake {n : ℕ} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IntegrableOn (mass p x) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0:ℝ), mass p x w) = ∑ i, p i * x i := by
  let f := fun i => (Set.Iic (p i)).indicator (fun _ => x i)
  have hf : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Set.Ioi (0:ℝ)) := by
    intro i _
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  have eq : mass p x = fun w => ∑ i, f i w := by
    funext w
    simp [mass, f, Set.indicator, mul_ite]
  rw [eq]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left (hp i), smul_eq_mul]

private noncomputable def cake {n : ℕ} (p x : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0:ℝ), min c (mass p x w)

private lemma best {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, x i ∈ A.dom) (c : ℝ) (hc : c ∈ A.dom) :
    IntegrableOn (fun w => min c (mass p x w)) (Set.Ioi 0) ∧
    (∃ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i, y i) ≤ c ∧
      cake p x c = ∑ i, p i * y i) ∧
    ∀ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) → (∑ i, y i) ≤ c →
      (∑ i, p i * y i) ≤ cake p x c := by
  obtain ⟨y, hy, hs, heq⟩ := pack p x hx Finset.univ c hc
  have h : (fun w => min c (mass p x w)) = mass p y := (funext heq).symm
  unfold cake
  rw [h]
  refine ⟨(linearCake p y hp).1, ⟨y, fun i => hy i (Finset.mem_univ _), hs,
    (linearCake p y hp).2⟩, ?_⟩
  intro z hz ht
  rw [← (linearCake p z hp).2]
  refine integral_mono (linearCake p z hp).1 (linearCake p y hp).1 ?_
  intro w
  rw [← h]
  apply le_min
  · apply le_trans _ ht
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (dom01 (hz i).1).1 (by split <;> norm_num)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i).2 (by split <;> norm_num)

private lemma fdCake {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hp : ∀ i j, 0 ≤ (b i).q (x i) j) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, cake (fun i => (b i).q (x i) j) (fun i => x i j) 1 := by
  let p := fun j i => (b i).q (x i) j
  let a := fun j i => x i j
  have opt (j) := best (p j) (a j) (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  choose y hy hs hv using fun j => (opt j).2.1
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i j => y j i, ⟨fun i j => (hy j i).1, hs⟩, fun i j => (hy j i).2, ?_⟩
    unfold dot
    rw [Finset.sum_comm (f := fun i j => (b i).q (x i) j * y j i)]
    exact Finset.sum_congr rfl fun j _ => hv j
  · rintro _ ⟨z, hz, hz', rfl⟩
    unfold dot
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (opt j).2.2 (fun i => z i j)
      (fun i => ⟨hz.1 i j, hz' i j⟩) (hz.2 j)

private lemma decompose {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hb : ∀ i, (b i).Valid A) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, itemOpt A (itemsAt b x j) := by
  have hp (i j) := ((hb i).2 _ (hx i)).1 j
  rw [fdCake b x hp hx]
  apply Finset.sum_congr rfl
  intro j _
  have h := best _ _ (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  obtain ⟨y, hy, hs, heq⟩ := h.2.1
  symm
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨y, ⟨hy, hs⟩, heq⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h.2.2 z hz.1 hz.2

private lemma fractional {n : ℕ} (a : Fin n → Item) (ha : ∀ i, ItemValid .divisible (a i)) :
    itemOpt .divisible a = fracKnap a := by
  unfold itemOpt fracKnap
  congr 1
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    let f := fun i => y i / (a i).2
    have eq (i) : f i * (a i).2 = y i := by
      by_cases h : (a i).2 = 0
      · have hz := le_antisymm ((hy.1 i).2.trans_eq h) (hy.1 i).1.1
        simp [h, hz]
      · exact div_mul_cancel₀ _ h
    refine ⟨f, ?_, by simpa only [eq] using hy.2, ?_⟩
    · intro i
      refine ⟨div_nonneg (hy.1 i).1.1 (ha i).2.1, ?_⟩
      rcases (ha i).2.1.eq_or_lt with h|h
      · simp [f, ← h]
      · exact (div_le_one h).mpr (hy.1 i).2
    · exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm (f i), eq]
  · rintro ⟨f, hf, hs, rfl⟩
    refine ⟨fun i => f i * (a i).2, ⟨?_, hs⟩, Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _⟩
    intro i
    have h := mul_le_of_le_one_left (ha i).2.1 (hf i).2
    exact ⟨⟨mul_nonneg (hf i).1 (ha i).2.1, h.trans (ha i).2.2⟩, h⟩

private lemma discrete {n : ℕ} (a : Fin n → Item) (ha : ∀ i, ItemValid .indivisible (a i)) :
    itemOpt .indivisible a = maxOrZero (Finset.univ.filter (fun i => (a i).2 = 1))
      (fun i => (a i).1) := by
  let s := Finset.univ.filter (fun i => (a i).2 = 1)
  let p := fun i => (a i).1
  let v := maxOrZero s p
  have hn : 0 ≤ v := by
    unfold v maxOrZero
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (ha i).1.trans (Finset.le_sup' p hi)
    · exact le_rfl
  apply IsGreatest.csSup_eq
  constructor
  · change ∃ y, ItemFeasible .indivisible a y ∧ v = ∑ i, (a i).1 * y i
    unfold v maxOrZero
    split_ifs with h
    · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' h p
      refine ⟨fun k => if k = i then 1 else 0, ⟨?_, by simp⟩, ?_⟩
      · intro k
        dsimp only
        split_ifs with hk
        · subst k
          exact ⟨oneDom _, (Finset.mem_filter.mp hi).2.ge⟩
        · exact ⟨by simp [Regime.dom], (dom01 (ha k).2).1⟩
      · simpa [mul_ite] using he
    · exact ⟨fun _ => 0, ⟨fun i => ⟨by simp [Regime.dom], (dom01 (ha i).2).1⟩, by simp⟩, by simp⟩
  · rintro _ ⟨y, hy, rfl⟩
    calc
      _ ≤ ∑ i, v * y i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hd : y i = 0 ∨ y i = 1 := (hy.1 i).1
        rcases hd with h|h
        · simp [h]
        · have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            le_antisymm (dom01 (ha i).2).2 (h ▸ (hy.1 i).2)⟩
          rw [h, mul_one, mul_one]
          unfold v maxOrZero
          rw [dif_pos (show s.Nonempty from ⟨i, hi⟩)]
          exact Finset.le_sup' p hi
      _ ≤ v := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hn hy.2

theorem solution {n m : ℕ} (b : Fin n → Buyer m) (x : Fin n → Vec m) :
    ((∀ i, (b i).Valid .divisible) → (∀ i, InDom .divisible (x i)) →
      FD .divisible b x = ∑ j, itemOpt .divisible (itemsAt b x j) ∧
      ∑ j, itemOpt .divisible (itemsAt b x j) = ∑ j, fracKnap (itemsAt b x j)) ∧
    ((∀ i, (b i).Valid .indivisible) → (∀ i, InDom .indivisible (x i)) →
      FD .indivisible b x = ∑ j, itemOpt .indivisible (itemsAt b x j) ∧
      ∑ j, itemOpt .indivisible (itemsAt b x j) =
        ∑ j, maxOrZero (Finset.univ.filter (fun i => x i j = 1)) (fun i => (b i).q (x i) j)) := by
  constructor
  · intro hb hx
    exact ⟨decompose b x hb hx, Finset.sum_congr rfl fun j _ =>
      fractional (itemsAt b x j) fun i => ⟨((hb i).2 _ (hx i)).1 j, hx i j⟩⟩
  · intro hb hx
    exact ⟨decompose b x hb hx, Finset.sum_congr rfl fun j _ =>
      discrete (itemsAt b x j) fun i => ⟨((hb i).2 _ (hx i)).1 j, hx i j⟩⟩
