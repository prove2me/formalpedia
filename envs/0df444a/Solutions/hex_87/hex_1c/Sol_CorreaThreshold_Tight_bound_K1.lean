-- Prove2me | solution 1 for CorreaThreshold.Tight.bound_K1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T12:15:12.088353+00:00
-- url     : https://prove2.me/submissions/60ff7d7c-4ba5-43b8-b3ab-2afcef4c6c78

import Definitions.hex_05.hex_a7.Def_CorreaThreshold_Tight_Setting

open CorreaThreshold.Tight SamuelCahnProphet.IID MeasureTheory
open scoped ENNReal

noncomputable section

private theorem high_gt_one (n : ℕ) (hn : 2 ≤ n) : 1 < hi n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (lt_div_iff₀ (sub_pos.mpr Real.exp_one_gt_two)).2 (by
    linarith [Real.exp_one_lt_three])

private def countOn {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ≥0∞ := by
  classical
  exact ∑ i ∈ s, if x i = 1 then 1 else 0

private def share {ι : Type*} (s : Finset ι) (j : ι) (x : ι → ℝ) : ℝ≥0∞ := by
  classical
  exact if x j = 1 then (countOn s x)⁻¹ else 0

private theorem countOn_eq_card {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    [DecidablePred (fun i => x i = 1)] :
    countOn s x = ((s.filter fun i => x i = 1).card : ℝ≥0∞) := by
  classical
  calc
    countOn s x = ∑ _i ∈ s.filter (fun i => x i = 1), (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      unfold countOn
      exact Finset.sum_congr rfl (fun i _ => by by_cases h : x i = 1 <;> simp [h])
    _ = _ := by simp

private theorem measurable_share {ι : Type*} (s : Finset ι) (j : ι) :
    Measurable (share s j) := by
  classical
  have h (i : ι) : Measurable (fun x : ι → ℝ => if x i = 1 then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  have hcount : Measurable (countOn s) := Finset.measurable_sum _ (fun i _ => h i)
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    hcount.inv measurable_const

private theorem shares_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ j ∈ s, share s j x = (if ∃ j ∈ s, x j = 1 then 1 else 0) := by
  classical
  simp only [share, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, countOn_eq_card]
  by_cases h : ∃ j ∈ s, x j = 1
  · have hn : (s.filter (fun j => x j = 1)).Nonempty := by
      simpa [Finset.nonempty_def] using h
    have hzero : ((s.filter (fun j => x j = 1)).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast hn.card_ne_zero
    simp [h, ENNReal.mul_inv_cancel hzero (by simp)]
  · have hh : s.filter (fun j => x j = 1) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      simpa [Finset.nonempty_def] using h
    simp [h, hh]

private theorem share_exchange {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    [IsFiniteMeasure μ] (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    (∫⁻ x, share s i x ∂(Measure.pi (fun _ : ι => μ))) =
      ∫⁻ x, share s j x ∂(Measure.pi (fun _ : ι => μ)) := by
  classical
  let e := Equiv.swap i j
  have he (l : ι) : l ∈ s ↔ e l ∈ s := by
    by_cases hli : l = i
    · subst l
      simp [e, hi, hj]
    · by_cases hlj : l = j
      · subst l
        simp [e, hi, hj]
      · simp [e, Equiv.swap_apply_of_ne_of_ne hli hlj]
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm
  have hp : MeasurePreserving E (Measure.pi (fun _ : ι => μ)) (Measure.pi (fun _ : ι => μ)) :=
    measurePreserving_piCongrLeft (α := fun _ : ι => ℝ) (fun _ => μ) e.symm
  calc
    _ = ∫⁻ x, share s j (E x) ∂(Measure.pi (fun _ : ι => μ)) := by
      apply lintegral_congr
      intro x
      have hE : E x = fun a => x (e a) := by
        funext a
        simpa only [Equiv.symm_apply_apply] using
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e.symm x (e a))
      rw [hE]
      have hcount : countOn s (fun a => x (e a)) = countOn s x := by
        unfold countOn
        exact Finset.sum_equiv e he (fun _ _ => rfl)
      unfold share
      rw [hcount]
      simp [e]
    _ = _ := (MeasurePreserving.lintegral_map_equiv (share s j) E hp).symm

private theorem share_bound {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    [IsFiniteMeasure μ] (s : Finset ι) {j : ι} (hj : j ∈ s) :
    (∫⁻ x, share s j x ∂(Measure.pi (fun _ : ι => μ))) =
      (Measure.pi (fun _ : ι => μ)) {x | ∃ i ∈ s, x i = 1} / s.card := by
  classical
  let ν := Measure.pi (fun _ : ι => μ)
  let A : Set (ι → ℝ) := {x | ∃ i ∈ s, x i = 1}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ i ∈ s, {x : ι → ℝ | x i = 1} by ext x; simp [A]]
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
      measurableSet_eq_fun (measurable_pi_apply i) measurable_const))
  have hsum : (s.card : ℝ≥0∞) * (∫⁻ x, share s j x ∂ν) = ν A := by
    calc
      _ = ∑ i ∈ s, ∫⁻ x, share s i x ∂ν := by
        rw [Finset.sum_congr rfl (fun i hi => share_exchange μ s hi hj)]
        simp [nsmul_eq_mul, ν]
      _ = ∫⁻ x, ∑ i ∈ s, share s i x ∂ν :=
        (lintegral_finsetSum s (fun i _ => measurable_share s i)).symm
      _ = ν A := by
        rw [← lintegral_indicator_one hA]
        apply lintegral_congr
        intro x
        rw [shares_sum]
        by_cases h : ∃ j ∈ s, x j = 1 <;> simp [A, Set.indicator, h]
  have hcard : (s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨j, hj⟩)
  rw [← hsum, mul_comm, ENNReal.mul_div_cancel_right hcard (by simp)]

private def replaceOne {ι : Type*} [DecidableEq ι] (j : ι) (x : ι → ℝ) : ι → ℝ :=
  fun i => if i = j then 1 else x i

private theorem measurable_replaceOne {ι : Type*} [DecidableEq ι] (j : ι) :
    Measurable (replaceOne j) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i = j <;> simp [replaceOne, h, measurable_pi_apply]

private theorem map_replaceOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (j : ι) (H : ℝ) (p q : ℝ≥0∞) (hp : p ≠ 0) (hpt : p ≠ ⊤)
    (hq : μ {H} = q) (hp' : ν {1} = p) :
    (Measure.pi (fun i : ι => if i = j then μ.restrict {H} else ν)).map (replaceOne j) =
      (q / p) • (Measure.pi (fun _ : ι => ν)).restrict {x | x j = 1} := by
  have hfin (i : ι) :
      IsFiniteMeasure (if i = j then μ.restrict {H} else ν) := by
    split_ifs <;> infer_instance
  let f (i : ι) (y : ℝ) : ℝ := if i = j then 1 else y
  have hfm (i : ι) : Measurable (f i) := by
    by_cases h : i = j <;> simp [f, h, measurable_id']
  have hmapfin (i : ι) :
      IsFiniteMeasure ((if i = j then μ.restrict {H} else ν).map (f i)) := by
    letI := hfin i
    infer_instance
  rw [show replaceOne j = (fun x i => f i (x i)) by rfl, Measure.pi_map_pi
    (fun i => (hfm i).aemeasurable)]
  have hset : {x : ι → ℝ | x j = 1} = Set.univ.pi (fun i : ι =>
      if i = j then ({1} : Set ℝ) else Set.univ) := by
    ext x
    constructor
    · intro hx i _
      change x j = 1 at hx
      by_cases h : i = j <;> simp [h, hx]
    · intro hx
      simpa using hx j (Set.mem_univ j)
  rw [hset, Measure.restrict_pi_pi]
  have hνfin (i : ι) : IsFiniteMeasure
      (ν.restrict (if i = j then ({1} : Set ℝ) else Set.univ)) := inferInstance
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  conv_lhs =>
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  conv_rhs =>
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hprod : (∏ x ∈ Finset.univ.erase j,
      (ν.restrict (if x = j then ({1} : Set ℝ) else Set.univ)) (A x)) =
    ∏ x ∈ Finset.univ.erase j, ((if x = j then μ.restrict {H} else ν).map (f x)) (A x) := by
    apply Finset.prod_congr rfl
    intro x hx
    simp [f, Finset.ne_of_mem_erase hx]
  rw [hprod]
  rw [← mul_assoc]
  congr 1
  simp only [if_pos rfl, f, if_true, Measure.restrict_singleton, hq, hp',
    Measure.map_smul, Measure.map_dirac' measurable_const, smul_eq_mul, Measure.smul_apply]
  rw [← mul_assoc, ENNReal.div_mul_cancel hp hpt]

private theorem first_card (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
  classical
  have h : (Finset.univ.filter (fun i : Fin m => i.val < k)) =
      (Finset.range k).attach.image (fun i =>
        (⟨i.val, (Finset.mem_range.mp i.property).trans_le hk⟩ : Fin m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and]
    constructor
    · intro hi
      exact ⟨⟨i.val, Finset.mem_range.2 hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact Finset.mem_range.mp j.property
  rw [h, Finset.card_image_of_injective _ (fun i j h => Subtype.ext (congrArg Fin.val h))]
  simp

private theorem weighted_geom_bound (p q : ℝ) (m k : ℕ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ 1 - q - p)
    (hr : 0 < 1 - q) (hk : k ≤ m) (hm : 0 < m)
    (hexp : p / 2 ≤ (m - 1 : ℕ) * q) :
    (1 - q) ^ m - (1 - q - p) ^ k * (1 - q) ^ (m - k) ≤
      1 - Real.exp (-(k : ℝ) * p) := by
  let r := 1 - q
  let t := (r - p) / r
  let v := Real.exp (-p)
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have ht0 : 0 ≤ t := div_nonneg ha hr.le
  have ht : t ≤ v := by
    have hpr : p ≤ p / r := (le_div_iff₀ hr).2 (by nlinarith [mul_le_mul_of_nonneg_left hr1 hp])
    have ht' : t = 1 - p / r := by dsimp [t]; rw [sub_div, div_self hr.ne']
    rw [ht']
    exact (by linarith : 1 - p / r ≤ 1 - p).trans (Real.one_sub_le_exp_neg p)
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  have ht1 := ht.trans hv1
  have hnorm : (r - p) ^ k * r ^ (m - k) = t ^ k * r ^ m := by
    rw [show r - p = t * r by exact (div_mul_cancel₀ _ hr.ne').symm, mul_pow, mul_assoc,
      ← pow_add, Nat.add_sub_of_le hk]
  have hcoeff : p * r ^ (m - 1) ≤ 1 - v := by
    have hrpow : r ^ (m - 1) ≤ Real.exp (-(p / 2)) := by
      calc
        r ^ (m - 1) ≤ Real.exp (-q) ^ (m - 1) :=
          pow_le_pow_left₀ hr.le (Real.one_sub_le_exp_neg q) _
        _ = Real.exp (-(↑(m - 1) * q)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(p / 2)) := Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left hrpow hp).trans ?_
    have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ p / 2 by positivity)
    rw [Real.sinh_eq] at hs
    have hs' := mul_le_mul_of_nonneg_right (show p ≤ Real.exp (p / 2) - Real.exp (-(p / 2)) by linarith [hs])
      (Real.exp_pos (-(p / 2))).le
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add] at hs'
    simpa [show p / 2 + -(p / 2) = 0 by ring, show -(p / 2) + -(p / 2) = -p by ring] using hs'
  change r ^ m - (r - p) ^ k * r ^ (m - k) ≤ _
  rw [hnorm, ← one_sub_mul, ← geom_sum_mul_of_le_one ht1,
    show Real.exp (-(k : ℝ) * p) = v ^ k by dsimp [v]; rw [← Real.exp_nat_mul]; ring_nf,
    ← geom_sum_mul_of_le_one hv1]
  have hrewrite : (1 - t) * r ^ m = p * r ^ (m - 1) := by
    have hm' : (m - 1) + 1 = m := by omega
    rw [← hm', pow_succ]
    dsimp [t]
    field_simp [show r ≠ 0 from hr.ne'] <;> ring
  rw [mul_assoc, hrewrite]
  exact mul_le_mul (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ ht0 ht i))
    hcoeff (by positivity) (by positivity)

private theorem active_mass {ι : Type*} [Fintype ι]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Finset ι) (a r : ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (h0 : μ {0} = ENNReal.ofReal a)
    (huniv : μ Set.univ = ENNReal.ofReal r) (hsupp : ∀ᵐ x ∂μ, x = 0 ∨ x = 1) :
    (Measure.pi (fun _ : ι => μ)) {x | ∃ j ∈ s, x j = 1} =
      ENNReal.ofReal (r ^ Fintype.card ι - a ^ s.card * r ^ (Fintype.card ι - s.card)) := by
  classical
  let ν := Measure.pi (fun _ : ι => μ)
  let A : Set (ι → ℝ) := {x | ∃ j ∈ s, x j = 1}
  let Z : Set (ι → ℝ) := Set.univ.pi (fun i : ι => if i ∈ s then {0} else Set.univ)
  have hZ : MeasurableSet Z := MeasurableSet.univ_pi fun i => by split_ifs <;> simp
  have heq : A =ᵐ[ν] Set.univ \ Z := by
    have hae : ∀ᵐ x ∂ν, ∀ i, x i = 0 ∨ x i = 1 := by
      exact ae_all_iff.2 (fun i => Measure.tendsto_eval_ae_ae (μ := fun _ : ι => μ) (i := i) hsupp)
    filter_upwards [hae] with x hx
    change (∃ j ∈ s, x j = 1) = (x ∈ Set.univ \ Z)
    apply propext
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Z, Set.mem_univ_pi]
    constructor
    · rintro ⟨j, hj, h⟩ hh
      have hh' := hh j
      simp [hj, h] at hh'
    · intro h
      by_contra! hh
      apply h
      intro i
      by_cases hi : i ∈ s
      · simp [hi, (hx i).resolve_right (hh i hi)]
      · simp [hi]
  have hmass0 : ν Set.univ = ENNReal.ofReal (r ^ Fintype.card ι) := by
    simp [ν, Measure.pi_univ, huniv, ENNReal.ofReal_pow hr]
  have hmassZ : ν Z = ENNReal.ofReal (a ^ s.card * r ^ (Fintype.card ι - s.card)) := by
    unfold ν Z
    rw [Measure.pi_pi]
    simp only [apply_ite μ, h0, huniv, Finset.prod_ite, Finset.prod_const]
    have hcs : (Finset.univ.filter fun i : ι => i ∉ s).card = Fintype.card ι - s.card := by
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset (Finset.subset_univ s)]
      simp
    simp [hcs, ENNReal.ofReal_mul (pow_nonneg ha _), ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hr]
  change ν A = _
  have hdiff := measure_sdiff (μ := ν) (Set.subset_univ Z) hZ.nullMeasurableSet
    (by rw [hmassZ]; simp)
  calc
    _ = ν (Set.univ \ Z) := measure_congr heq
    _ = ν Set.univ - ν Z := hdiff
    _ = _ := by rw [hmass0, hmassZ, ENNReal.ofReal_sub _ (by positivity)]

private theorem choose_slots {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (hE : E.Nonempty) (j : ι) :
    ∃ S : Finset ι, j ∈ S ∧ S.card = E.card ∧ S.erase j ⊆ E := by
  by_cases hj : j ∈ E
  · exact ⟨E, hj, rfl, Finset.erase_subset _ _⟩
  obtain ⟨k, hk⟩ := hE
  refine ⟨insert j (E.erase k), by simp, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hk]
  · simpa [Finset.erase_insert, show j ∉ E.erase k from fun h => hj (Finset.mem_of_mem_erase h)]
      using Finset.erase_subset k E

private theorem reward_bound (n k : ℕ) (H : ℝ) (hH : 1 < H)
    (x : Fin (n ^ 2) → ℝ) (j : Fin (n ^ 2)) (hj : x j = H)
    (hx : ∀ i ≠ j, x i = 0 ∨ x i = 1)
    (S : Finset (Fin (n ^ 2))) (hSj : j ∈ S)
    (hS : ∀ i ∈ S.erase j, i.val < k) :
    ENNReal.ofReal (ratioS (kRule n k) x) ≤
      1 + ENNReal.ofReal H * share S j (replaceOne j x) := by
  classical
  let E : Finset (Fin (n ^ 2)) := Finset.univ.filter (fun i => i.val < k ∧ x i = 1)
  have hjE : j ∉ E := by simp [E, hj, hH.ne']
  have hH' : 1 < ENNReal.ofReal H := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < H)).2 hH
  have hacc : (Finset.univ.filter (fun i => kRule n k i < ENNReal.ofReal (x i))) = insert j E := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = j
    · subst i
      by_cases ht : j.val < k <;> simp [kRule, ht, hj, hH', zero_lt_one.trans hH']
    · rcases hx i hi with hi0 | hi1
      · by_cases ht : i.val < k <;> simp [kRule, E, hi, ht, hi0]
      · by_cases ht : i.val < k <;> simp [kRule, E, hi, ht, hi1]
  have hsum : (∑ i ∈ E, x i) = (E.card : ℝ) := by
    trans ∑ _i ∈ E, (1 : ℝ)
    · exact Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2.2)
    · simp
  have hSB : (S.filter (fun i => replaceOne j x i = 1)) ⊆ insert j E := by
    intro i hi
    by_cases hh : i = j
    · simp [hh]
    have hiS := (Finset.mem_filter.mp hi).1
    have hi1 : x i = 1 := by simpa [replaceOne, hh] using (Finset.mem_filter.mp hi).2
    have hik := hS i (Finset.mem_erase.mpr ⟨hh, hiS⟩)
    simp [E, hi1, hik]
  have hcount : countOn S (replaceOne j x) ≤ (↑(E.card + 1) : ℝ≥0∞) := by
    rw [countOn_eq_card, ← Finset.card_insert_of_notMem hjE]
    exact_mod_cast Finset.card_le_card hSB
  have hInv : (↑(E.card + 1) : ℝ≥0∞)⁻¹ ≤ (countOn S (replaceOne j x))⁻¹ :=
    ENNReal.inv_le_inv.mpr hcount
  unfold ratioS
  dsimp only
  rw [hacc, Finset.sum_insert hjE, hsum, Finset.card_insert_of_notMem hjE, hj]
  have hpos : 0 < (↑(E.card + 1) : ℝ) := by positivity
  have hH0 : 0 ≤ H := by linarith
  have hcoef : ((E.card : ℝ) / ↑(E.card + 1)) ≤ 1 := by
    apply (div_le_one hpos).2
    push_cast
    linarith
  rw [add_comm H, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hcoef
  · rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
    have hreplace : replaceOne j x j = 1 := by simp [replaceOne]
    simp only [share, hreplace, if_pos rfl, ENNReal.ofReal_natCast]
    exact mul_le_mul_right hInv _
  
theorem solution (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n ^ 2) :
    (∫⁻ x in {x | Kcount n x = 1}, ENNReal.ofReal (ratioS (kRule n k) x)
      ∂(iidLaw (lawN n) (n ^ 2))) ≤
      ENNReal.ofReal ((1 / (n : ℝ)) *
        (1 + (n : ℝ) ^ 2 / ((Real.exp 1 - 2) * k) *
          (1 - Real.exp (-(k : ℝ) / n)))) := by
  classical
  let m := n ^ 2
  let p : ℝ := 1 / (n : ℝ)
  let q : ℝ := 1 / (n : ℝ) ^ 3
  let r := 1 - q
  let a := r - p
  let H := hi n
  let μ := lawN n
  let B : Set ℝ := {0, 1}
  let C : Set ℝ := insert H B
  let υ := μ.restrict B
  let ν := iidLaw μ m
  let E : Finset (Fin m) := Finset.univ.filter (fun i => i.val < k)
  let T (j : Fin m) : Set (Fin m → ℝ) := Set.univ.pi (fun i => if i = j then {H} else B)
  let L := 1 - Real.exp (-(k : ℝ) * p)
  let f (x : Fin m → ℝ) := ENNReal.ofReal (ratioS (kRule n k) x)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hp : 0 < p := by positivity
  have hq : 0 ≤ q := by positivity
  have hp' : p ≤ 1 / 2 := by dsimp [p]; gcongr
  have hqp : q = p ^ 3 := by dsimp [q, p]; ring
  have hq' : q ≤ 1 / 8 := by rw [hqp]; nlinarith [pow_le_pow_left₀ hp.le hp' 3]
  have ha : 0 ≤ a := by dsimp [a, r]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hH : 1 < H := high_gt_one n hn
  have hH0 : H ≠ 0 := by linarith
  have hL : 0 ≤ L := by dsimp [L]; exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hμform : μ = ENNReal.ofReal q • Measure.dirac H +
      ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal a • Measure.dirac 0 := by
    change lawN n = _
    rw [show a = 1 - 1 / (n : ℝ) - 1 / (n : ℝ) ^ 3 by dsimp [a, r, p, q]; ring]
    rfl
  haveI : IsFiniteMeasure μ := ⟨by rw [hμform]; simp [ENNReal.add_lt_top]⟩
  have hB : MeasurableSet B := by dsimp [B]; measurability
  have hμH : μ {H} = ENNReal.ofReal q := by
    rw [hμform]
    simp [Set.indicator, ne_of_lt hH, hH0, Ne.symm hH0]
  have hυ1 : υ {1} = ENNReal.ofReal p := by
    unfold υ
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_eq_left.mpr (by simp [B])]
    rw [hμform]
    simp [Set.indicator, hH.ne']
  have hυ0 : υ {0} = ENNReal.ofReal a := by
    unfold υ
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_eq_left.mpr (by simp [B])]
    rw [hμform]
    simp [Set.indicator, hH0]
  have hυuniv : υ Set.univ = ENNReal.ofReal r := by
    rw [Measure.restrict_apply_univ, hμform]
    simp [B, Set.indicator, hH0, hH.ne', ← ENNReal.ofReal_add hp.le ha]
    congr 1
    dsimp [a]
    ring
  have hυsupp : ∀ᵐ x ∂υ, x = 0 ∨ x = 1 := by
    filter_upwards [ae_restrict_mem (μ := μ) hB] with x hx
    simpa [B] using hx
  have hsupp : ∀ᵐ x ∂ν, ∀ i, x i ∈ C := by
    have hμC : ∀ᵐ x ∂μ, x ∈ C := by
      apply ae_iff.2
      rw [hμform]
      simp [C, B, Measure.dirac_apply, Set.indicator]
    exact ae_all_iff.2 (fun i => Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => μ) (i := i) hμC)
  have hE : E.card = k := first_card m k hk
  have hEnz : E.Nonempty := Finset.card_pos.mp (hE ▸ (show 0 < k by omega))
  have hexp : p / 2 ≤ (m - 1 : ℕ) * q := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    dsimp [m, p, q]
    push_cast
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 3)).2
    field_simp [hn0.ne']
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hLbound : r ^ m - a ^ k * r ^ (m - k) ≤ L :=
    weighted_geom_bound p q m k hp.le hq ha hr hk hm hexp
  have hT (j : Fin m) : MeasurableSet (T j) :=
    MeasurableSet.univ_pi fun i => by split_ifs <;> simp [hB]
  have hK : MeasurableSet {x : Fin m → ℝ | Kcount n x = 1} := by
    have heq : {x : Fin m → ℝ | Kcount n x = 1} =
        ⋃ j : Fin m, Set.univ.pi (fun i : Fin m => if i = j then ({H} : Set ℝ) else {H}ᶜ) := by
      ext x
      simp only [Set.mem_setOf_eq, Kcount, Finset.card_eq_one, Set.mem_iUnion, Set.mem_univ_pi]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, fun i => ?_⟩
        have hh : x i = H ↔ i = j := by
          simpa [H] using (Finset.ext_iff.mp hj i)
        by_cases hi : i = j
        · subst i
          simpa using hh.mpr rfl
        · simpa [hi] using (not_congr hh).mpr hi
      · rintro ⟨j, hj⟩
        refine ⟨j, Finset.ext fun i => ?_⟩
        have hh := hj i
        by_cases hi : i = j <;> simp [hi] at hh <;> simp [hi, H] at hh ⊢ <;> tauto
    rw [heq]
    exact MeasurableSet.iUnion (fun _ => MeasurableSet.univ_pi (fun _ => by split_ifs <;> simp))
  have hcover : (∫⁻ x in {x : Fin m → ℝ | Kcount n x = 1}, f x ∂ν) ≤
      ∑ j : Fin m, ∫⁻ x in T j, f x ∂ν := by
    rw [← lintegral_indicator hK]
    calc
      _ ≤ ∫⁻ x, (⋃ j : Fin m, T j).indicator f x ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hsupp] with x hx
        by_cases hh : x ∈ {x : Fin m → ℝ | Kcount n x = 1}
        · have hh' : (Finset.univ.filter (fun i : Fin m => x i = H)).card = 1 := hh
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hh'
          have hxT : x ∈ T j := by
            apply Set.mem_univ_pi.mpr
            intro i
            have hi : x i = H ↔ i = j := by simpa using (Finset.ext_iff.mp hj i)
            by_cases h : i = j
            · subst i
              simpa using hi.mpr rfl
            · have hnH := (hx i : x i = H ∨ x i ∈ B).resolve_left (fun hxH => h (hi.mp hxH))
              simpa [h] using hnH
          rw [Set.indicator_of_mem hh, Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨j, hxT⟩)]
        · simp [Set.indicator_of_notMem hh]
      _ ≤ _ := by
        rw [lintegral_indicator (MeasurableSet.iUnion hT)]
        simpa using (lintegral_iUnion_le (μ := ν) T f)
  have hsingle (j : Fin m) : (∫⁻ x in T j, f x ∂ν) ≤
      ENNReal.ofReal q + ENNReal.ofReal H *
        (ENNReal.ofReal q / ENNReal.ofReal p) * (ENNReal.ofReal L / k) := by
    obtain ⟨S, hSj, hSc, hS⟩ := choose_slots E hEnz j
    have hkS : S.card = k := hSc.trans hE
    have hmT : ν.restrict (T j) = Measure.pi (fun i : Fin m =>
        if i = j then μ.restrict {H} else υ) := by
      unfold ν iidLaw T
      rw [Measure.restrict_pi_pi]
      congr 1
      funext i
      by_cases hi : i = j <;> simp [hi, υ]
    have hprob : ν (T j) ≤ ENNReal.ofReal q := by
      change Measure.pi (fun _ : Fin m => μ) _ ≤ _
      rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [if_pos rfl, if_true]
      rw [hμH]
      have hprod : (∏ i ∈ Finset.univ.erase j,
          μ (if i = j then ({H} : Set ℝ) else B)) ≤ 1 := by
        apply Finset.prod_le_one'
        intro i hi
        simp only [if_neg (Finset.ne_of_mem_erase hi)]
        have h := hυuniv
        rw [Measure.restrict_apply_univ] at h
        rw [h, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hr1
      simpa using mul_le_mul_right hprod (ENNReal.ofReal q)
    have htransport := map_replaceOne μ υ j H (ENNReal.ofReal p) (ENNReal.ofReal q)
      (by positivity) (by simp) hμH hυ1
    have hshare : (∫⁻ x in T j, share S j (replaceOne j x) ∂ν) ≤
        (ENNReal.ofReal q / ENNReal.ofReal p) * (ENNReal.ofReal L / k) := by
      rw [← lintegral_map (measurable_share S j) (measurable_replaceOne j), hmT, htransport,
        lintegral_smul_measure, smul_eq_mul]
      apply mul_le_mul_right
      calc
        _ ≤ ∫⁻ x, share S j x ∂(Measure.pi (fun _ : Fin m => υ)) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ / k := by rw [share_bound υ S hSj, hkS]
        _ ≤ _ := by
          rw [active_mass υ S a r ha hr.le hυ0 hυuniv hυsupp, Fintype.card_fin, hkS]
          exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hLbound) _
    have hfM : Measurable (fun x => share S j (replaceOne j x)) :=
      (measurable_share S j).comp (measurable_replaceOne j)
    calc
      _ ≤ ∫⁻ x in T j, (1 + ENNReal.ofReal H * share S j (replaceOne j x)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := ν) (hT j)] with x hx
        have hxj : x j = H := by simpa [T] using hx j (Set.mem_univ j)
        have hx' (i : Fin m) (hi : i ≠ j) : x i = 0 ∨ x i = 1 := by
          have hh := hx i (Set.mem_univ i)
          simpa [T, hi, B] using hh
        exact reward_bound n k H hH x j hxj hx' S hSj
          (fun i hi => (Finset.mem_filter.mp (hS hi)).2)
      _ = ν (T j) + ENNReal.ofReal H *
          (∫⁻ x in T j, share S j (replaceOne j x) ∂ν) := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ hfM]
        simp [hT j]
      _ ≤ _ := by
        rw [mul_assoc]
        exact add_le_add hprob (mul_le_mul_right hshare _)
  change (∫⁻ x in {x | Kcount n x = 1}, f x ∂ν) ≤ _
  refine hcover.trans ((Finset.sum_le_sum (fun j _ => hsingle j)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkn : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hHpos : 0 ≤ H := by linarith
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_natCast k,
    ← ENNReal.ofReal_div_of_pos hkn, ← ENNReal.ofReal_div_of_pos hp,
    ← ENNReal.ofReal_mul hHpos, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hq (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [m, p, q, H, hi, L]
  push_cast
  rw [show -(k : ℝ) * (1 / (n : ℝ)) = -(k : ℝ) / n by ring]
  have he : Real.exp 1 - 2 ≠ 0 := (sub_pos.mpr Real.exp_one_gt_two).ne'
  field_simp [hn0.ne', hkn.ne', he]
  <;> ring_nf <;> exact le_rfl
