-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_vote_margin_bound_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:23:19.471055+00:00
-- url     : https://prove2.me/submissions/a13c4190-6605-4954-94d8-7d3f86278fe0

import Theorems.hex_17.hex_ba.Thm_FoundationsML_MultiClass_multiclass_vote_sampling_margin_tail
import Theorems.hex_41.hex_85.Thm_FoundationsML_MultiClass_multiclass_vote_sampling_large_margin_tail
import Theorems.hex_5e.hex_48.Thm_FoundationsML_MultiClass_empirical_frequency_lower_tail

open Classical MeasureTheory Finset in
theorem solution {X L J : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype J] [Nonempty J]
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : J → X → L → ℝ) (hh : ∀ j x l, h j x l = 0 ∨ h j x l = 1)
    (hmeas : ∀ j l, Measurable fun x => h j x l)
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ →
        D.real {z | ∑ j, a j * h j z.1 z.2 - (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
            (fun l => ∑ j, a j * h j z.1 l) ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i => ∑ j, a j * h j (S i).1 (S i).2 -
            (univ.erase (S i).2).sup' univ_nontrivial.erase_nonempty
              (fun l => ∑ j, a j * h j (S i).1 l) ≤ θ).card : ℝ) +
          Fintype.card L * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log ((N + 1) * Fintype.card J ^ N / δ) / (2 * m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  -- margins
  set mar : (X → L → ℝ) → X × L → ℝ := fun F z => F z.1 z.2 -
    (univ.erase z.2).sup' univ_nontrivial.erase_nonempty (fun l => F z.1 l) with hmar
  have mar_meas : ∀ F : X → L → ℝ, (∀ l, Measurable fun x => F x l) → Measurable (mar F) := by
    intro F hF
    apply measurable_from_prod_countable_left
    intro y
    simp only [hmar]
    refine (hF y).sub ?_
    have hs := Finset.measurable_sup' (univ_nontrivial.erase_nonempty (a := y))
      (f := fun l x => F x l) (fun l _ => hF l)
    have e : (fun x => (univ.erase y).sup' univ_nontrivial.erase_nonempty (fun l => F x l)) =
        (univ.erase y).sup' univ_nontrivial.erase_nonempty (fun l x => F x l) := by
      funext x; rw [Finset.sup'_apply]
    rw [e]; exact hs
  set g : (Fin N → J) → X → L → ℝ := fun v x l => (1 / (N : ℝ)) * ∑ k, h (v k) x l with hg
  have g_meas : ∀ v l, Measurable fun x => g v x l := fun v l =>
    (Finset.measurable_sum _ fun k _ => hmeas (v k) l).const_mul _
  set B : (Fin N → J) → Fin (N + 1) → Set (X × L) :=
    fun v c => {z | mar (g v) z ≤ ((c : ℕ) : ℝ) / N} with hB
  have hBm : ∀ v c, MeasurableSet (B v c) := fun v c =>
    measurableSet_le (mar_meas _ (g_meas v)) measurable_const
  set K : ℝ := (N + 1) * Fintype.card J ^ N with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ N + 1 := by linarith
    have h2 : (1 : ℝ) ≤ (Fintype.card J : ℝ) ^ N :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    nlinarith
  set ε : ℝ := Real.sqrt (Real.log (K / δ) / (2 * m)) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  set μ := Measure.pi fun _ : Fin m => D with hμ
  set Bad : (Fin N → J) × Fin (N + 1) → Set (Fin m → X × L) := fun p =>
    {S | (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B p.1 p.2).card : ℝ) + ε ≤
      D.real (B p.1 p.2)} with hBad
  have hBadm : ∀ p, MeasurableSet (Bad p) := by
    intro p
    have e : (fun S : Fin m → X × L =>
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B p.1 p.2).card : ℝ) + ε) =
        fun S => (1 / (m : ℝ)) * ∑ i, (B p.1 p.2).indicator (fun _ => (1 : ℝ)) (S i) + ε := by
      funext S
      rw [natCast_card_filter]
      congr 2
    have hf : Measurable fun S : Fin m → X × L =>
        (1 / (m : ℝ)) * ((univ.filter fun i => S i ∈ B p.1 p.2).card : ℝ) + ε := by
      rw [e]
      exact ((Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator (hBm p.1 p.2)).comp (measurable_pi_apply i)).const_mul _).add
          measurable_const
    exact measurableSet_le hf measurable_const
  refine ⟨(⋃ p, Bad p)ᶜ, (MeasurableSet.iUnion hBadm).compl, ?_, ?_⟩
  · -- probability of the good event
    rw [measureReal_compl (MeasurableSet.iUnion hBadm), probReal_univ]
    have hU : μ.real (⋃ p, Bad p) ≤ K * Real.exp (-2 * m * ε ^ 2) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      have hp : ∀ p, μ.real (Bad p) ≤ Real.exp (-2 * m * ε ^ 2) := fun p =>
        FoundationsML.MultiClass.empirical_frequency_lower_tail D (B p.1 p.2) (hBm p.1 p.2)
          m hm ε hε0
      refine (sum_le_sum fun p _ => hp p).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, hK]
      push_cast; ring
    rcases le_or_gt δ K with hδK | hδK
    · have hlog : 0 ≤ Real.log (K / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      have hε2 : ε ^ 2 = Real.log (K / δ) / (2 * m) := by
        rw [hε, Real.sq_sqrt (by positivity)]
      have hexp : K * Real.exp (-2 * m * ε ^ 2) = δ := by
        rw [hε2, show -2 * (m : ℝ) * (Real.log (K / δ) / (2 * m)) = -Real.log (K / δ) by
          field_simp, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
      linarith
    · have : 0 ≤ μ.real (⋃ p, Bad p) := measureReal_nonneg
      have : μ.real (⋃ p, Bad p) ≤ 1 := measureReal_le_one
      linarith
  · intro S hS a ha0 ha1 θ hθ
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hS
    set e := Real.exp (-(N * θ ^ 2 / 8)) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    set fa : X → L → ℝ := fun x l => ∑ j, a j * h j x l with hfa
    have fa_meas : ∀ l, Measurable fun x => fa x l := fun l =>
      Finset.measurable_sum _ fun j _ => (hmeas j l).const_mul _
    set w : (Fin N → J) → ℝ := fun v => ∏ k, a (v k) with hw
    have hw0 : ∀ v, 0 ≤ w v := fun v => prod_nonneg fun k _ => ha0 _
    have hw1 : ∑ v, w v = 1 := by
      have hp : ∑ v : Fin N → J, ∏ k, a (v k) = (∑ j, a j) ^ N := by
        rw [Finset.sum_pow', Fintype.piFinset_univ]
      rw [hw, hp, ha1, one_pow]
    -- threshold index
    set c : ℕ := min ⌊(N : ℝ) * θ / 2⌋₊ N with hc
    have hcN : c < N + 1 := Nat.lt_succ_of_le (min_le_right _ _)
    set cF : Fin (N + 1) := ⟨c, hcN⟩ with hcF
    -- integrality of N * margin(g v)
    have natsum : ∀ f : Fin N → ℝ, (∀ k, f k = 0 ∨ f k = 1) →
        ∃ n : ℕ, ∑ k, f k = n ∧ n ≤ N := by
      intro f hf
      refine ⟨(univ.filter fun k => f k = 1).card, ?_, ?_⟩
      · rw [natCast_card_filter]
        refine sum_congr rfl fun k _ => ?_
        rcases hf k with e' | e' <;> simp [e']
      · exact (card_filter_le _ _).trans (by simp)
    have hint : ∀ v z, ∃ n : ℤ, (N : ℝ) * mar (g v) z = n ∧ (n : ℝ) ≤ N := by
      intro v z
      obtain ⟨y', _, hsup⟩ := exists_mem_eq_sup' (univ_nontrivial.erase_nonempty (a := z.2))
        (fun l => g v z.1 l)
      obtain ⟨n1, e1, hn1⟩ := natsum (fun k => h (v k) z.1 z.2) (fun k => hh _ _ _)
      obtain ⟨n2, e2, _⟩ := natsum (fun k => h (v k) z.1 y') (fun k => hh _ _ _)
      refine ⟨(n1 : ℤ) - n2, ?_, ?_⟩
      · show (N : ℝ) * (g v z.1 z.2 - (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
          (fun l => g v z.1 l)) = _
        rw [hsup]; simp only [hg]; rw [e1, e2]; push_cast; field_simp
      · push_cast
        have : (n1 : ℝ) ≤ N := by exact_mod_cast hn1
        have : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
        linarith
    have hBθ : ∀ v, {z | mar (g v) z ≤ θ / 2} = B v cF := by
      intro v
      ext z
      simp only [hB, Set.mem_ofPred_eq, hcF]
      obtain ⟨n, hn, hnN⟩ := hint v z
      have e1 : mar (g v) z = n / N := by field_simp; linarith
      rw [e1, div_le_div_iff_of_pos_right hNR]
      set A := (N : ℝ) * θ / 2 with hA
      have hA0 : 0 ≤ A := by positivity
      constructor
      · intro h1
        have h2 : (n : ℝ) ≤ A := by
          have : (n : ℝ) / N ≤ θ / 2 := h1
          rw [div_le_iff₀ hNR] at this; linarith
        rcases le_or_gt n 0 with hn0 | hn0
        · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
          have : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
          linarith
        · have hnat : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0.le
          have h3 : n.toNat ≤ ⌊A⌋₊ := Nat.le_floor (by rw [hnat]; exact h2)
          have h4 : n.toNat ≤ N := by
            have : (n.toNat : ℝ) ≤ N := by rw [hnat]; exact hnN
            exact_mod_cast this
          have h5 : n.toNat ≤ c := le_min h3 h4
          have : (n.toNat : ℝ) ≤ c := by exact_mod_cast h5
          linarith
      · intro h1
        have h2 : (c : ℝ) ≤ A := by
          have : c ≤ ⌊A⌋₊ := min_le_left _ _
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hA0)
        show (n : ℝ) / N ≤ θ / 2
        rw [div_le_iff₀ hNR]; linarith
    -- good-event inequality for every sampled vote
    have hgood : ∀ v, D.real {z | mar (g v) z ≤ θ / 2} ≤
        (1 / (m : ℝ)) * ((univ.filter fun i => mar (g v) (S i) ≤ θ / 2).card : ℝ) + ε := by
      intro v
      have hnb := hS (v, cF)
      simp only [hBad, Set.mem_ofPred_eq, not_le] at hnb
      rw [hBθ v]
      have : (univ.filter fun i => mar (g v) (S i) ≤ θ / 2) =
          (univ.filter fun i => S i ∈ B v cF) := by
        refine filter_congr fun i _ => ?_
        rw [← hBθ v]; rfl
      rw [this]; exact hnb.le
    -- step 1: integrate the sampling bound for nonpositive margins
    have hA0m : MeasurableSet {z | mar fa z ≤ 0} :=
      measurableSet_le (mar_meas _ fa_meas) measurable_const
    have hAvm : ∀ v, MeasurableSet {z | mar (g v) z ≤ θ / 2} := fun v =>
      measurableSet_le (mar_meas _ (g_meas v)) measurable_const
    have hpt1 : ∀ z, {z | mar fa z ≤ 0}.indicator (fun _ => (1 : ℝ)) z ≤
        ∑ v, w v * {z | mar (g v) z ≤ θ / 2}.indicator (fun _ => (1 : ℝ)) z + e := by
      intro z
      by_cases hz : mar fa z ≤ 0
      · have h6 := FoundationsML.MultiClass.multiclass_vote_sampling_margin_tail N hN a ha0 ha1
          (fun j l => h j z.1 l) (fun j l => hh j z.1 l) z.2 θ hθ hz
        have hsplit : ∀ v, w v * {z | mar (g v) z ≤ θ / 2}.indicator (fun _ => (1 : ℝ)) z =
            w v - w v * (if θ / 2 < (1 / (N : ℝ)) * ∑ i, h (v i) z.1 z.2 -
              (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
                (fun l => (1 / (N : ℝ)) * ∑ i, h (v i) z.1 l) then (1 : ℝ) else 0) := by
          intro v
          have hc : (θ / 2 < (1 / (N : ℝ)) * ∑ i, h (v i) z.1 z.2 -
              (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
                (fun l => (1 / (N : ℝ)) * ∑ i, h (v i) z.1 l)) ↔ θ / 2 < mar (g v) z := Iff.rfl
          by_cases hA : mar (g v) z ≤ θ / 2
          · rw [Set.indicator_of_mem (show z ∈ {z | mar (g v) z ≤ θ / 2} from hA),
              if_neg (fun h' => absurd (hc.1 h') (not_lt.2 hA))]
            ring
          · rw [Set.indicator_of_notMem (show z ∉ {z | mar (g v) z ≤ θ / 2} from hA),
              if_pos (hc.2 (lt_of_not_ge hA))]
            ring
        rw [Set.indicator_of_mem (show z ∈ {z | mar fa z ≤ 0} from hz)]
        simp only [hsplit, sum_sub_distrib, hw1]
        linarith
      · rw [Set.indicator_of_notMem (show z ∉ {z | mar fa z ≤ 0} from hz)]
        exact add_nonneg (sum_nonneg fun v _ => mul_nonneg (hw0 v)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) he0
    have hstep1 : D.real {z | mar fa z ≤ 0} ≤
        ∑ v, w v * D.real {z | mar (g v) z ≤ θ / 2} + e := by
      have hi : ∀ (A : Set (X × L)), MeasurableSet A →
          Integrable (A.indicator (1 : X × L → ℝ)) D := fun A hA =>
        (integrable_const (1 : ℝ)).indicator hA
      have hsumi : Integrable (fun z => ∑ v, w v * {z | mar (g v) z ≤ θ / 2}.indicator
          (1 : X × L → ℝ) z) D :=
        integrable_finsetSum _ fun v _ => (hi _ (hAvm v)).const_mul (w v)
      have h1 : ∫ z, {z | mar fa z ≤ 0}.indicator (1 : X × L → ℝ) z ∂D ≤
          ∫ z, (∑ v, w v * {z | mar (g v) z ≤ θ / 2}.indicator (1 : X × L → ℝ) z + e) ∂D :=
        integral_mono (hi _ hA0m) (hsumi.add (integrable_const e)) (fun z => hpt1 z)
      rw [integral_indicator_one hA0m, integral_add hsumi (integrable_const e),
        integral_finsetSum _ (fun v _ => (hi _ (hAvm v)).const_mul (w v)), integral_const,
        probReal_univ, one_smul] at h1
      simp only [integral_const_mul, integral_indicator_one (hAvm _)] at h1
      exact h1
    -- step 3: average the large-margin sampling bound over the sample
    have hpt3 : ∀ z, ∑ v, w v * (if mar (g v) z ≤ θ / 2 then (1 : ℝ) else 0) ≤
        (if mar fa z ≤ θ then (1 : ℝ) else 0) + ((Fintype.card L : ℝ) - 1) * e := by
      intro z
      have hk : (0 : ℝ) ≤ (Fintype.card L : ℝ) - 1 := by
        have : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
        linarith
      by_cases hz : mar fa z ≤ θ
      · rw [if_pos hz]
        have : ∑ v, w v * (if mar (g v) z ≤ θ / 2 then (1 : ℝ) else 0) ≤ ∑ v, w v :=
          sum_le_sum fun v _ => by
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact hw0 v
        rw [hw1] at this
        nlinarith
      · rw [if_neg hz, zero_add]
        push Not at hz
        have h7 := FoundationsML.MultiClass.multiclass_vote_sampling_large_margin_tail N hN a ha0
          ha1 (fun j l => h j z.1 l) (fun j l => hh j z.1 l) z.2 θ hθ hz
        exact h7
    have hstep3 : ∑ v, w v * ((1 / (m : ℝ)) *
        ((univ.filter fun i => mar (g v) (S i) ≤ θ / 2).card : ℝ)) ≤
        (1 / (m : ℝ)) * ((univ.filter fun i => mar fa (S i) ≤ θ).card : ℝ) +
          ((Fintype.card L : ℝ) - 1) * e := by
      simp only [natCast_card_filter]
      have : ∑ v, w v * ((1 / (m : ℝ)) * ∑ i, (if mar (g v) (S i) ≤ θ / 2 then (1 : ℝ) else 0)) =
          (1 / (m : ℝ)) * ∑ i, ∑ v, w v * (if mar (g v) (S i) ≤ θ / 2 then (1 : ℝ) else 0) := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring
      rw [this]
      have h2 : ∑ i, ∑ v, w v * (if mar (g v) (S i) ≤ θ / 2 then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, ((if mar fa (S i) ≤ θ then (1 : ℝ) else 0) + ((Fintype.card L : ℝ) - 1) * e) :=
        sum_le_sum fun i _ => hpt3 (S i)
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hmR).le
      rw [mul_add, ← mul_assoc, one_div_mul_cancel hmR.ne', one_mul] at h3
      exact h3
    -- combine
    have hstep2 : ∑ v, w v * D.real {z | mar (g v) z ≤ θ / 2} ≤
        ∑ v, w v * ((1 / (m : ℝ)) *
          ((univ.filter fun i => mar (g v) (S i) ≤ θ / 2).card : ℝ)) + ε := by
      calc ∑ v, w v * D.real {z | mar (g v) z ≤ θ / 2}
          ≤ ∑ v, w v * ((1 / (m : ℝ)) *
            ((univ.filter fun i => mar (g v) (S i) ≤ θ / 2).card : ℝ) + ε) :=
            sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hgood v) (hw0 v)
        _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
    change D.real {z | mar fa z ≤ 0} ≤
      (1 / (m : ℝ)) * ((univ.filter fun i => mar fa (S i) ≤ θ).card : ℝ) +
        Fintype.card L * e + ε
    linarith
