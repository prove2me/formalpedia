-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:36.29971+00:00
-- url     : https://prove2.me/submissions/42c2d219-16d9-459f-bd1d-1f04b380cc13

import Mathlib
import Definitions.hex_f4.hex_3a.Def_SingleSampleCombPI_XOS_Supplement_Knapsack

open scoped ENNReal

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open MeasureTheory

private noncomputable def ordered {n : ℕ} (r : Fin n → Item) :=
  ((List.finRange n).map r).mergeSort (fun a b => decide (b.1 ≤ a.1))

private lemma orderPerm {n : ℕ} (r : Fin n → Item) :
    (ordered r).Perm ((List.finRange n).map r) := List.mergeSort_perm _ _

private lemma orderedSum {n : ℕ} (r : Fin n → Item) (f : Item → ℝ) :
    ((ordered r).map f).sum = ∑ i, f (r i) := by
  rw [((orderPerm r).map f).sum_eq, ← List.ofFn_id, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma orderedMem {n : ℕ} (r : Fin n → Item) {a : Item} (h : a ∈ ordered r) :
    ∃ i, r i = a := by
  obtain ⟨i, _, h⟩ := List.mem_map.mp ((orderPerm r).mem_iff.mp h)
  exact ⟨i, h⟩

private lemma scan_tail (L : List Item) (hl : L.Pairwise (fun a b => b.1 ≤ a.1))
    (hn : ∀ a ∈ L, 0 ≤ a.2) (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    t < quantileScan L u ↔ u < (L.map (fun a => if t < a.1 then a.2 else 0)).sum := by
  induction L generalizing u with
  | nil => simp [quantileScan, not_lt.mpr ht, not_lt.mpr hu]
  | cons a L ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hl
    have hn' (b) (h : b ∈ L) := hn b (List.mem_cons_of_mem _ h)
    let f := fun b : Item => if t < b.1 then b.2 else 0
    have hp : 0 ≤ (L.map f).sum := by
      refine List.sum_nonneg fun z hz => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      unfold f; split <;> [exact hn' b hb; exact le_rfl]
    simp only [List.map_cons, List.sum_cons, quantileScan]
    split_ifs with h hta hta
    · exact iff_of_true hta (h.trans_le (le_add_of_nonneg_right hp))
    · have he : (L.map f).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
        exact if_neg (not_lt.mpr ((ha b hb).trans (le_of_not_gt hta)))
      rw [zero_add, he]
      exact iff_of_false hta (not_lt.mpr hu)
    · rw [ih hs hn' _ (sub_nonneg.mpr (le_of_not_gt h))]
      exact sub_lt_iff_lt_add'.trans Iff.rfl
    · have he : (L.map f).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
        exact if_neg (not_lt.mpr ((ha b hb).trans (le_of_not_gt hta)))
      rw [ih hs hn' _ (sub_nonneg.mpr (le_of_not_gt h)), zero_add, he]
      exact iff_of_false (not_lt.mpr (sub_nonneg.mpr (le_of_not_gt h))) (not_lt.mpr hu)

private lemma scan_mem (L : List Item) (u : ℝ) (h : u < (L.map Prod.snd).sum) :
    0 ≤ u → ∃ a ∈ L, quantileScan L u = a.1 := by
  induction L generalizing u with
  | nil => simp at h; exact fun hu => (not_lt_of_ge hu h).elim
  | cons a L ih =>
    intro _
    rw [quantileScan]
    split_ifs with ha
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · simp only [List.map_cons, List.sum_cons] at h
      obtain ⟨b, hb, he⟩ := ih _ (sub_lt_iff_lt_add'.mpr h) (sub_nonneg.mpr (le_of_not_gt ha))
      exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

private lemma quant_mem {n : ℕ} (r : Fin n → Item) (h : 1 ≤ ∑ i, (r i).2)
    {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) : ∃ i, densityQuantile r u = (r i).1 := by
  obtain ⟨a, ha, he⟩ := scan_mem (ordered r) u
    (by rw [orderedSum]; exact hu.2.trans_le h) hu.1
  obtain ⟨i, rfl⟩ := orderedMem r ha
  exact ⟨i, he⟩

private lemma scan_meas (L : List Item) : Measurable (quantileScan L) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    simp only [show quantileScan (a :: L) = fun u =>
      if u < a.2 then a.1 else quantileScan L (u-a.2) by funext; rw [quantileScan]]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (ih.comp (measurable_id.sub measurable_const))

private lemma qmeas {n : ℕ} (r : Fin n → Item) : Measurable (densityQuantile r) :=
  scan_meas (ordered r)

private lemma uconst (a : ℝ) : uavg (fun _ => a) = a := by
  simp [uavg]

private lemma ucongr {f g : ℝ → ℝ} (h : ∀ u ∈ Set.Ico (0:ℝ) 1, f u = g u) :
    uavg f = uavg g := by
  unfold uavg
  rw [← setIntegral_congr_set Ico_ae_eq_Icc (f := f), ← setIntegral_congr_set Ico_ae_eq_Icc (f := g)]
  exact setIntegral_congr_fun measurableSet_Ico h

private def reverseCoins (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun := fun c i => !(c i)
  invFun := fun c i => !(c i)
  left_inv := by intro c; funext i; simp
  right_inv := by intro c; funext i; simp

private noncomputable def S {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :=
  fun i => (gogPair (V i) (c i)).1

private noncomputable def R {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :=
  fun i => (gogPair (V i) (c i)).2

private lemma swapS {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :
    S V (reverseCoins n c) = R V c := by
  funext i; simp [S, R, reverseCoins, gogPair]; cases c i <;> rfl

private lemma swapR {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :
    R V (reverseCoins n c) = S V c := by
  funext i; simp [S, R, reverseCoins, gogPair]; cases c i <;> rfl

private lemma validPair {n : ℕ} {V : Fin n → Fin 2 → Item} (hV : FilledDistinct V)
    (c : Fin n → Bool) (i : Fin n) :
    ItemValid .divisible (S V c i) ∧ ItemValid .divisible (R V c i) := by
  unfold S R gogPair
  cases c i <;> simp [hV.1]



private lemma qtail {n : ℕ} (r : Fin n → Item) (hr : ∀ i, ItemValid .divisible (r i))
    (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    t < densityQuantile r u ↔ u < ∑ i, if t < (r i).1 then (r i).2 else 0 := by
  have sorted : (ordered r).Pairwise (fun a b => b.1 ≤ a.1) := by
    have h := List.pairwise_mergeSort (le := fun a b : Item => decide (b.1 ≤ a.1))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ h k => k.trans h)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun a b => le_total _ _)
      ((List.finRange n).map r)
    simpa only [ordered, decide_eq_true_eq] using h
  have hn (a) (ha : a ∈ ordered r) : 0 ≤ a.2 := by
    obtain ⟨i, rfl⟩ := orderedMem r ha
    exact (hr i).2.1
  have h := scan_tail _ sorted hn t ht u hu
  rw [orderedSum] at h
  exact h

private lemma tail {n : ℕ} (r : Fin n → Item) (hr : ∀ i, ItemValid .divisible (r i))
    (t : ℝ) (ht : 0 ≤ t) :
    knapTail r t = uavg (fun u => if t < densityQuantile r u then 1 else 0) := by
  let M := ∑ i, if t < (r i).1 then (r i).2 else 0
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => by split <;> [exact (hr i).2.1; exact le_rfl]
  have htau (u : ℝ) (hu : 0 ≤ u) : t < densityQuantile r u ↔ u < M := by
    exact qtail r hr t ht u hu
  unfold uavg
  rw [← setIntegral_congr_set Ico_ae_eq_Icc]
  symm
  calc
    _ = ∫ u in Set.Ico (0:ℝ) 1, (Set.Iio M).indicator (fun _ => (1:ℝ)) u := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro u hu
      simp [Set.indicator, htau u hu.1]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio, Set.Ico_inter_Iio, setIntegral_const,
        Real.volume_real_Ico, sub_zero, max_eq_left (le_min zero_le_one hm), smul_eq_mul, mul_one]
      rfl



private noncomputable def masked {n : ℕ} (t : ℝ) (s : Fin n → Item) : Fin n → Item :=
  fun i => ((s i).1, if (s i).1 ≤ t then (s i).2 else 0)

private lemma maskvalid {n : ℕ} {s : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    (t : ℝ) (i) : ItemValid .divisible (masked t s i) := by
  refine ⟨(hs i).1, ?_⟩
  simp only [masked]
  split <;> [exact (hs i).2; simp [Regime.dom]]

private lemma qnn {n : ℕ} {s : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    (u : ℝ) : 0 ≤ densityQuantile s u := by
  have h : ∀ a ∈ ordered s, 0 ≤ a.1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := orderedMem s ha
    exact (hs i).1
  change 0 ≤ quantileScan (ordered s) u
  generalize ordered s = L at *
  induction L generalizing u with
  | nil => simp [quantileScan]
  | cons a L ih =>
    rw [quantileScan]
    split
    · exact h a List.mem_cons_self
    · exact ih _ (fun b hb => h b (List.mem_cons_of_mem a hb))

private lemma maskedMass {n : ℕ} (t : ℝ) (s : Fin n → Item) (z : ℝ) :
    (∑ i, if z < (masked t s i).1 then (masked t s i).2 else 0) = mediumMass s z t := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [masked]
  split_ifs <;> grind

private lemma qmasked {n : ℕ} {s : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    {t z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) :
    z < densityQuantile (masked t s) u ↔ u < mediumMass s z t := by
  rw [qtail _ (maskvalid hs t) _ hz _ hu, maskedMass]

private lemma adjusted {n : ℕ} {s : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    (t : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    densityQuantile (masked t s) u ≤
      densityQuantile s (knapTail s t + (1 - knapTail s t) * u) := by
  let a := ∑ i, if t < (s i).1 then (s i).2 else 0
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => by split <;> [exact (hs i).2.1; exact le_rfl]
  let v := min 1 a + (1 - min 1 a) * u
  have hv : 0 ≤ v := add_nonneg (le_min zero_le_one ha)
    (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) hu.1)
  let z := densityQuantile s v
  have hz : 0 ≤ z := qnn hs _
  by_contra! h
  have hm : u < mediumMass s z t := (qmasked hs hz hu.1).mp h
  have hzt : z < t := by
    by_contra! ht
    have he : mediumMass s z t = 0 := Finset.sum_eq_zero fun i _ =>
      if_neg (fun h => (not_lt_of_ge ht) (h.1.trans_le h.2))
    exact (not_lt.mpr hu.1) (hm.trans_eq he)
  have he : (∑ i, if z < (s i).1 then (s i).2 else 0) = a + mediumMass s z t := by
    unfold a mediumMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> grind
  have hv' : v < a + mediumMass s z t := add_lt_add_of_le_of_lt (min_le_right _ _)
    ((mul_le_of_le_one_left hu.1 (sub_le_self _ (le_min zero_le_one ha))).trans_lt hm)
  exact (lt_irrefl z) ((qtail s hs z hz v hv).mpr (he.symm ▸ hv'))

private noncomputable def room {n : ℕ} (r : Fin n → Item) (t z : ℝ) : ℝ :=
  max 0 (1 - mediumMass r z t)

private lemma residualInt {n : ℕ} {r : Fin n → Item} (hr : ∀ i, ItemValid .divisible (r i))
    (t : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    IntegrableOn (fun u => room r t (f u)) (Set.Icc (0:ℝ) 1) := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun u => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold room mediumMass
    apply Measurable.max measurable_const
    apply Measurable.sub measurable_const
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    by_cases h : (r i).1 ≤ t
    · simp only [h, and_true]
      exact Measurable.ite (measurableSet_lt hf measurable_const) measurable_const measurable_const
    · simp [h]
  · have hn : 0 ≤ mediumMass r (f u) t := Finset.sum_nonneg fun i _ => by
      split <;> [exact (hr i).2.1; exact le_rfl]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ hn)

private lemma residualMono {n : ℕ} {r : Fin n → Item} (hr : ∀ i, ItemValid .divisible (r i))
    (t : ℝ) : Monotone (room r t) := by
  intro x y h
  refine max_le_max le_rfl (sub_le_sub le_rfl (Finset.sum_le_sum fun i _ => ?_))
  have h0 := (hr i).2.1
  split_ifs <;> grind

private noncomputable def score {n : ℕ} (t : ℝ) (s r : Fin n → Item) : ℝ :=
  uavg fun u => room r t (densityQuantile (masked t s) u)

private lemma condAvg {n : ℕ} {s : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    (hf : 1 ≤ ∑ i, (s i).2) (t : ℝ) (ht : 0 ≤ t) (hne : ∀ i, (s i).1 ≠ t) (f : ℝ → ℝ) :
    uavg (fun u => if densityQuantile s u < t then f u else 0) =
      (1-knapTail s t) * uavg (fun u => f (knapTail s t + (1-knapTail s t)*u)) := by
  let a := knapTail s t
  have ha : 0 ≤ a := le_min zero_le_one (Finset.sum_nonneg fun i _ => by
    split <;> [exact (hs i).2.1; exact le_rfl])
  have ha1 : a ≤ 1 := min_le_left _ _
  calc
    _ = uavg ((Set.Ici a).indicator f) := by
      apply ucongr
      intro u hu
      obtain ⟨i, hi⟩ := quant_mem s hf hu
      have he : densityQuantile s u < t ↔ a ≤ u := by
        rw [← not_lt, show a = knapTail s t from rfl, knapTail, lt_min_iff, ← qtail _ hs _ ht _ hu.1]
        have h := hne i
        grind
      simp [Set.indicator, he]
    _ = ∫ u in a..1, f u := by
      unfold uavg
      rw [← setIntegral_congr_set Ico_ae_eq_Icc, setIntegral_indicator measurableSet_Ici,
        Set.Ico_inter_Ici, sup_eq_right.mpr ha, integral_Ico_eq_integral_Ioc,
        intervalIntegral.integral_of_le ha1]
    _ = _ := by
      unfold uavg
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero,
        mul_one, add_sub_cancel]

private lemma scoreLower {n : ℕ} {s r : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    (hr : ∀ i, ItemValid .divisible (r i)) (hf : 1 ≤ ∑ i, (s i).2)
    (t : ℝ) (ht : 0 ≤ t) (hne : ∀ i, (s i).1 ≠ t) :
    (1-knapTail s t) * score t s r ≤
      uavg (fun u => if densityQuantile s u < t then room r t (densityQuantile s u) else 0) := by
  rw [condAvg hs hf t ht hne (fun u => room r t (densityQuantile s u))]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (min_le_left _ _))
  exact setIntegral_mono_on (residualInt hr t _ (qmeas _))
    (residualInt hr t _ ((qmeas _).comp (measurable_const.add (measurable_const.mul measurable_id))))
    measurableSet_Icc (fun u hu => residualMono hr t (adjusted hs t hu))

private lemma scoreAsEvent {n : ℕ} {s r : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    (hr : ∀ i, ItemValid .divisible (r i)) (t : ℝ) :
    score t s r = uavg fun u => uavg fun v =>
      if densityQuantile (masked t r) v ≤ densityQuantile (masked t s) u then 1 else 0 := by
  apply ucongr
  intro u _
  let z := densityQuantile (masked t s) u
  have hz := qnn (maskvalid hs t) u
  have he : room r t z = 1 - knapTail (masked t r) z := by
    unfold room knapTail
    rw [maskedMass]
    simp only [min_def, max_def]; split_ifs <;> linarith
  change room r t z = _
  rw [he, tail _ (maskvalid hr t) z hz]
  have hi : IntegrableOn (fun v => if z < densityQuantile (masked t r) v then (1:ℝ) else 0)
      (Set.Icc (0:ℝ) 1) := by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_const (qmeas _))
        measurable_const measurable_const).aestronglyMeasurable
    · split <;> norm_num
  conv_lhs => lhs; rw [← uconst 1]
  unfold uavg
  rw [← integral_sub (integrable_const _) hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => by
    change (1:ℝ) - (if z < densityQuantile (masked t r) v then 1 else 0) =
      if densityQuantile (masked t r) v ≤ z then 1 else 0
    split_ifs <;> grind)

private lemma scorePair {n : ℕ} {s r : Fin n → Item} (hs : ∀ i, ItemValid .divisible (s i))
    (hr : ∀ i, ItemValid .divisible (r i)) (t : ℝ) : 1 ≤ score t s r + score t r s := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  let X := densityQuantile (masked t s)
  let Y := densityQuantile (masked t r)
  let f := fun u v => if Y v ≤ X u then (1:ℝ) else 0
  let g := fun u v => if X u ≤ Y v then (1:ℝ) else 0
  have hf : Integrable (Function.uncurry f) (μ.prod μ) := by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (Measurable.ite (measurableSet_le ((qmeas _).comp measurable_snd)
        ((qmeas _).comp measurable_fst)) measurable_const measurable_const).aestronglyMeasurable
    · unfold Function.uncurry f; split <;> norm_num
  have hg : Integrable (Function.uncurry g) (μ.prod μ) := by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (Measurable.ite (measurableSet_le ((qmeas _).comp measurable_fst)
        ((qmeas _).comp measurable_snd)) measurable_const measurable_const).aestronglyMeasurable
    · unfold Function.uncurry g; split <;> norm_num
  rw [scoreAsEvent hs hr, scoreAsEvent hr hs]
  change 1 ≤ (∫ u, ∫ v, f u v ∂μ ∂μ) + (∫ v, ∫ u, g u v ∂μ ∂μ)
  rw [← integral_integral_swap hg]
  have hf' : Integrable (fun u => ∫ v, f u v ∂μ) μ := hf.integral_prod_left
  have hg' : Integrable (fun u => ∫ v, g u v ∂μ) μ := hg.integral_prod_left
  have one : (∫ _ : ℝ, (1:ℝ) ∂μ) = 1 := uconst 1
  rw [← integral_add hf' hg']
  refine one.ge.trans (integral_mono_ae (integrable_const _) (hf'.add hg') ?_)
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with u hu hv
  have hf'' : Integrable (f u) μ := hu
  have hg'' : Integrable (g u) μ := hv
  change 1 ≤ (∫ v, f u v ∂μ) + (∫ v, g u v ∂μ)
  rw [← integral_add hf'' hg'']
  refine one.ge.trans (integral_mono (integrable_const _) (hf''.add hg'') ?_)
  intro v
  simp only [Pi.add_apply, f, g]
  split_ifs <;> grind

private lemma scoreMono {n : ℕ} {s r s' r' : Fin n → Item}
    (hs : ∀ i, ItemValid .divisible (s i)) (hr : ∀ i, ItemValid .divisible (r i))
    (hs' : ∀ i, ItemValid .divisible (s' i)) (hr' : ∀ i, ItemValid .divisible (r' i))
    {t : ℝ} (ha : ∀ z, mediumMass s z t ≤ mediumMass s' z t)
    (hb : ∀ z, mediumMass r' z t ≤ mediumMass r z t) : score t s r ≤ score t s' r' := by
  apply setIntegral_mono_on (residualInt hr t _ (qmeas _)) (residualInt hr' t _ (qmeas _)) measurableSet_Icc
  intro u hu
  have hq : densityQuantile (masked t s) u ≤ densityQuantile (masked t s') u := by
    by_contra! h
    have hn := qnn (maskvalid hs' t) u
    exact (lt_irrefl _) ((qmasked hs' hn hu.1).mpr (((qmasked hs hn hu.1).mp h).trans_le (ha _)))
  exact (residualMono hr t hq).trans (max_le_max le_rfl (sub_le_sub le_rfl (hb _)))

private abbrev Coins (n : ℕ) := Fin n → Bool

private def swapOne {n : ℕ} (i : Fin n) : Equiv.Perm (Coins n × Coins n) where
  toFun := fun p => (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))
  invFun := fun p => (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private def mix {n : ℕ} (I : Finset (Fin n)) (p : Coins n × Coins n) : Coins n :=
  fun j => if j ∈ I then p.1 j else p.2 j

private lemma association {n : ℕ} (f g : Coins n → ℝ)
    (h : ∀ (c d : Coins n) (i : Fin n) (a b : Bool),
      f (Function.update c i a) < f (Function.update c i b) →
      g (Function.update d i a) ≤ g (Function.update d i b)) :
    (∑ c, f c) * ∑ d, g d ≤ (Fintype.card (Coins n) : ℝ) * ∑ c, f c * g c := by
  let T := fun (I : Finset (Fin n)) (p : Coins n × Coins n) => f p.1 * g (mix I p)
  have step (I : Finset (Fin n)) (i : Fin n) (hi : i ∉ I) : (∑ p, T I p) ≤ ∑ p, T (insert i I) p := by
    have eq (J : Finset (Fin n)) : (∑ p, (T J p + T J (swapOne i p))) = 2 * ∑ p, T J p := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp (swapOne i) (T J), two_mul]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [← eq I, ← eq (insert i I)]
    apply Finset.sum_le_sum
    intro p _
    have em (b : Bool) : Function.update (mix I p) i b =
        fun j => if j = i then b else mix I p j := by
      funext j; by_cases e : j=i <;> simp [e]
    have e1 : mix I (swapOne i p) = Function.update (mix I p) i (p.1 i) := by
      rw [em]; funext j; by_cases e : j=i <;> simp [mix, swapOne, e, hi]
    have e2 : mix (insert i I) p = Function.update (mix I p) i (p.1 i) := by
      rw [em]; funext j; by_cases e : j=i <;> simp [mix, e]
    have e3 : mix (insert i I) (swapOne i p) = mix I p := by
      funext j; by_cases e : j=i <;> simp [mix, swapOne, e, hi]
    have e4 : Function.update (mix I p) i (p.2 i) = mix I p := by
      rw [em]; funext j; by_cases e : j=i <;> simp [mix, e, hi]
    have e5 : (swapOne i p).1 = Function.update p.1 i (p.2 i) := rfl
    unfold T
    rw [e1, e2, e3, e5]
    rcases lt_trichotomy (f p.1) (f (Function.update p.1 i (p.2 i))) with hlt|heq|hgt
    · have hh := h p.1 (mix I p) i (p.1 i) (p.2 i) (by simpa using hlt)
      rw [e4] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hlt.le)]
    · rw [heq, add_comm]
    · have hh := h p.1 (mix I p) i (p.2 i) (p.1 i) (by simpa using hgt)
      rw [e4] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hgt.le)]
  have mono (I : Finset (Fin n)) : (∑ p, T ∅ p) ≤ ∑ p, T I p := by
    induction I using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i I hi ih => exact ih.trans (step I i hi)
  have q := mono Finset.univ
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at q
  have h0 (p : Coins n × Coins n) : mix ∅ p = p.2 := by funext; simp [mix]
  have h1 (p : Coins n × Coins n) : mix Finset.univ p = p.1 := by funext; simp [mix]
  simp only [T, h0, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at q
  simpa only [← Finset.mul_sum, ← Finset.sum_mul] using q

private lemma scoreStep {n : ℕ} {V : Fin n → Fin 2 → Item} (hV : FilledDistinct V)
    (t : ℝ) (c d : Coins n) (i : Fin n) (a b : Bool)
    (h : 1 - knapTail (S V (Function.update c i a)) t <
      1 - knapTail (S V (Function.update c i b)) t) :
    score t (S V (Function.update d i a)) (R V (Function.update d i a)) ≤
      score t (S V (Function.update d i b)) (R V (Function.update d i b)) := by
  have hne : a ≠ b := by intro e; subst b; exact (lt_irrefl _) h
  have hi : t < (gogPair (V i) a).1.1 := by
    by_contra ht
    apply (not_le_of_gt h)
    refine sub_le_sub le_rfl (min_le_min le_rfl (Finset.sum_le_sum fun j _ => ?_))
    by_cases hj : j=i
    · subst j
      have hn := (validPair hV (Function.update c i b) i).1.2.1
      simp only [S, Function.update_self] at hn ⊢
      rw [if_neg ht]; split <;> [exact hn; exact le_rfl]
    · simp [S, hj]
  have hb : t < (gogPair (V i) b).2.1 := by cases a <;> cases b <;> first | exact hi | contradiction
  apply scoreMono (fun j => (validPair hV _ j).1) (fun j => (validPair hV _ j).2)
    (fun j => (validPair hV _ j).1) (fun j => (validPair hV _ j).2)
  · intro z
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j=i
    · subst j
      have hn := (validPair hV (Function.update d i b) i).1.2.1
      simp only [S, Function.update_self] at hn ⊢
      rw [if_neg (fun k => (not_le.mpr hi) k.2)]
      split <;> [exact hn; exact le_rfl]
    · simp [S, hj]
  · intro z
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j=i
    · subst j
      have hn := (validPair hV (Function.update d i a) i).2.2.1
      simp only [R, Function.update_self] at hn ⊢
      rw [if_neg (fun k => (not_le.mpr hb) k.2)]
      split <;> [exact hn; exact le_rfl]
    · simp [R, hj]

theorem solution {n : ℕ} (V : Fin n → Fin 2 → Item)
    (hV : FilledDistinct V) (t : ℝ) (ht : 0 ≤ t)
    (hne : ∀ i k, (V i k).1 ≠ t) :
    quantileExp V (fun _ _ τs _ => if τs < t then 1 else 0) ≤
      2 * quantileExp V (fun _ r τs _ =>
        if τs < t then max 0 (1 - mediumMass r τs t) else 0) := by
  let f := fun c => 1 - knapTail (S V c) t
  let g := fun c => score t (S V c) (R V c)
  let N := (Fintype.card (Coins n) : ℝ)
  have hp : 0 < N := by unfold N; positivity
  have hf (c) : 0 ≤ f c := sub_nonneg.mpr (min_le_left _ _)
  have hc (c : Coins n) (i) : (S V c i).1 ≠ t := by
    unfold S gogPair; cases c i <;> exact hne _ _
  have h1 (c : Coins n) : uavg (fun u => uavg (fun _ =>
      if densityQuantile (S V c) u < t then 1 else 0)) = f c := by
    simp only [uconst]
    rw [condAvg (fun j => (validPair hV c j).1) (hV.2.2 c) t ht (hc c) (fun _ => 1), uconst, mul_one]
  have h2 (c : Coins n) : f c * g c ≤ uavg (fun u => uavg (fun _ =>
      if densityQuantile (S V c) u < t then room (R V c) t (densityQuantile (S V c) u) else 0)) := by
    simp only [uconst]
    exact scoreLower (fun j => (validPair hV c j).1) (fun j => (validPair hV c j).2)
      (hV.2.2 c) t ht (hc c)
  have hg : N ≤ 2 * ∑ c, g c := by
    have hsum : ∑ _ : Coins n, (1:ℝ) ≤ ∑ c, (g c + g (reverseCoins n c)) := by
      apply Finset.sum_le_sum
      intro c _
      unfold g
      rw [swapS, swapR]
      exact scorePair (fun j => (validPair hV c j).1) (fun j => (validPair hV c j).2) t
    rw [Finset.sum_add_distrib, Equiv.sum_comp (reverseCoins n) g] at hsum
    simpa [N, two_mul] using hsum
  have hfg := association f g (scoreStep hV t)
  have bound : (∑ c, f c) ≤ 2 * ∑ c, f c * g c := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hfg, mul_le_mul_of_nonneg_left hg (Finset.sum_nonneg (s := Finset.univ) (fun c _ => hf c))]
  unfold quantileExp avgR
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ∑ c, f c := Finset.sum_congr rfl fun c _ => h1 c
    _ ≤ _ := bound.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => h2 c) (by norm_num))
