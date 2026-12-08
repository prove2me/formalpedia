-- Prove2me | solution 1 for RRV16.lemma_6_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T19:45:32.222917+00:00
-- url     : https://prove2.me/submissions/6090c7ea-e86b-4680-9d89-476949cac296
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_ee.Thm_RRV16_fair_walk_maximal_weak_law

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

private theorem rrv63_fair :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / 2 : ℝ) ≤ ((Finset.univ.filter (fun w : Fin n → Bool =>
        ∃ j : Fin n, 1 * Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ))) ≤
          (∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0))).card : ℝ) /
        (2 : ℝ)^n := by
  classical
  let S {n : ℕ} (w : Fin n → Bool) (j : Fin n) : ℝ :=
    ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0
  let d {n : ℕ} (j : Fin n) := Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))
  let M {n : ℕ} (w : Fin n → Bool) := ⨆ j : Fin n, S w j / d j
  let bad {n : ℕ} (w : Fin n → Bool) := Real.sqrt 2 - 1 ≤ |M w - Real.sqrt 2|
  have hε : 0 < Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have law := RRV16.fair_walk_maximal_weak_law (Real.sqrt 2 - 1) hε
  have half := (tendsto_order.1 law).2 (1 / 2 : ℝ) (by norm_num)
  change ∀ᶠ n : ℕ in atTop, ((Finset.univ.filter (@bad n)).card : ℝ) / (2 : ℝ) ^ n < 1 / 2 at half
  apply eventually_atTop.1
  filter_upwards [half, eventually_ge_atTop 1] with n hn hpos
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let E (w : Fin n → Bool) := ∃ j : Fin n, 1 * d j ≤ S w j
  change 1 / 2 ≤ ((Finset.univ.filter E).card : ℝ) / (2 : ℝ) ^ n
  have good_to_cross (w : Fin n → Bool) (hw : ¬ bad w) : E w := by
    change ¬ Real.sqrt 2 - 1 ≤ |M w - Real.sqrt 2| at hw
    have hM : 1 < M w := by linarith [(abs_lt.mp (lt_of_not_ge hw)).1]
    obtain ⟨j, hj⟩ : ∃ j : Fin n, 1 < S w j / d j := by
      by_contra! hall
      exact (not_lt_of_ge (ciSup_le hall)) hM
    have hden : 0 < d j := by
      rcases (Real.sqrt_nonneg (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))).lt_or_eq with h | h
      · exact h
      · change 0 = d j at h
        rw [← h, div_zero] at hj
        linarith
    exact ⟨j, ((lt_div_iff₀ hden).1 hj).le⟩
  have hsubset : (Finset.univ.filter (fun w : Fin n → Bool => ¬ bad w)) ⊆
      Finset.univ.filter E := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good_to_cross w (Finset.mem_filter.mp hw).2⟩
  have hpartition := Finset.card_filter_add_card_filter_not (s := Finset.univ) (@bad n)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpartition
  have htotal : ((Finset.univ.filter (@bad n)).card : ℝ) +
      ((Finset.univ.filter (fun w : Fin n → Bool => ¬ bad w)).card : ℝ) = (2 : ℝ)^n := by
    exact_mod_cast hpartition
  have hgood : ((Finset.univ.filter (fun w : Fin n → Bool => ¬ bad w)).card : ℝ) ≤
      ((Finset.univ.filter E).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset
  have hdpos : 0 < (2 : ℝ) ^ n := by positivity
  apply (le_div_iff₀ hdpos).2
  linarith [(div_lt_iff₀ hdpos).1 hn]

private theorem rrv63_compare (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (w : Fin n → Bool) (j : Fin n),
        c * Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ))) ≤
          (∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0) →
        let e := Real.exp (1 / (n : ℝ))
        let m := (e - 1) / (e + 1)
        let σ := Real.sqrt (1 - m ^ 2)
        (c / 4) * σ * Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ) / δ)) ≤
          ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) - m else 0 := by
  have lim : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lim.eventually_ge_atTop (max (-Real.log δ) ((2/c)^2)))
  refine ⟨max 3 N, le_max_left .., ?_⟩
  intro n hn w j hraw
  have hn3 : 3 ≤ n := le_trans (le_max_left ..) hn
  have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn' : 0 < (n : ℝ) := by linarith
  have hlgn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let L := Real.log (Real.log (n : ℝ))
  let t := (j.val : ℝ) + 1
  let e := Real.exp (1 / (n : ℝ))
  let m := (e - 1) / (e + 1)
  let raw (i : Fin n) : ℝ := if i ≤ j then (if w i then 1 else -1) else 0
  let centered (i : Fin n) : ℝ := if i ≤ j then (if w i then 1 else -1) - m else 0
  change c * Real.sqrt (t * L) ≤ ∑ i, raw i at hraw
  change (c / 4) * Real.sqrt (1 - m^2) * Real.sqrt (t * Real.log (Real.log (n : ℝ) / δ)) ≤
    ∑ i, centered i
  have hlarge : max (-Real.log δ) ((2/c)^2) ≤ L := hN n (le_trans (le_max_right ..) hn)
  have hL : (2/c)^2 ≤ L := le_trans (le_max_right ..) hlarge
  have hL0 : 0 ≤ L := le_trans (sq_nonneg _) hL
  have ht : 1 ≤ t := by simp [t]
  have ht0 : 0 ≤ t := by linarith
  have hlog : Real.log (Real.log (n : ℝ) / δ) ≤ 4 * L := by
    rw [Real.log_div hlgn.ne' hδ.ne']
    have h := le_trans (le_max_left ..) hlarge
    change L - Real.log δ ≤ 4 * L
    linarith
  have hsqrt : Real.sqrt (t * Real.log (Real.log (n : ℝ) / δ)) ≤
      2 * Real.sqrt (t * L) := by
    calc
      _ ≤ Real.sqrt (4 * (t * L)) := Real.sqrt_le_sqrt (by
        calc
          _ ≤ t * (4 * L) := mul_le_mul_of_nonneg_left hlog ht0
          _ = _ := by ring)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hs : 2 ≤ c * Real.sqrt (t*L) := by
    have hsmall : (2/c)^2 ≤ t * L := hL.trans (le_mul_of_one_le_left hL0 ht)
    have hs' := Real.sqrt_le_sqrt hsmall
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / c)] at hs'
    linarith [(div_le_iff₀ hc).mp hs']
  have hσ : Real.sqrt (1 - m^2) ≤ 1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
      _ = 1 := Real.sqrt_one
  have he : 0 < e := Real.exp_pos _
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hm : 0 ≤ m := div_nonneg (by linarith) (by positivity)
  have hm' : m ≤ 1 / (n : ℝ) := by
    calc
      m ≤ (e - 1) / e := by
        apply div_le_div_of_nonneg_left (by linarith) he (by linarith)
      _ = 1 - Real.exp (-(1 / (n : ℝ))) := by
        rw [Real.exp_neg]; change (e - 1) / e = 1 - e⁻¹
        field_simp
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  have hnm : (n : ℝ) * m ≤ 1 := by
    simpa [mul_comm, hn'.ne'] using (mul_le_mul_of_nonneg_left hm' hn'.le)
  have hcenter : ∑ i, raw i ≤ (∑ i, centered i) + 1 := by
    calc
      _ ≤ ∑ i, (centered i + m) := Finset.sum_le_sum (fun i _ => by
        dsimp [raw, centered]
        split <;> linarith)
      _ = (∑ i, centered i) + (n : ℝ) * m := by simp [Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  calc
    _ ≤ (c / 4) * 1 * Real.sqrt (t * Real.log (Real.log (n : ℝ) / δ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ (by positivity))
        (Real.sqrt_nonneg _)
    _ ≤ (c / 4) * 1 * (2 * Real.sqrt (t * L)) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ ≤ ∑ i, centered i := by linarith

private theorem rrv63_transfer {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n)
    (bits : Fin n → Ω → Bool) (hmeas : ∀ i, Measurable (bits i))
    (hind : iIndepFun bits P)
    (hbias : ∀ i, P.real {ω | bits i ω = true} =
      Real.exp (1 / (n : ℝ)) / (1 + Real.exp (1 / (n : ℝ))))
    (E : Finset (Fin n → Bool)) :
    Real.exp (-1) * ((E.card : ℝ) / 2 ^ n) ≤
      P.real {ω | (fun i => bits i ω) ∈ E} := by
  classical
  let x : ℝ := 1 / (n : ℝ)
  let q : ℝ := Real.exp (-x) / 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hmarg (i : Fin n) (b : Bool) : q ≤ P.real (bits i ⁻¹' {b}) := by
    have htrue : P.real (bits i ⁻¹' {true}) = Real.exp x / (1 + Real.exp x) := hbias i
    have hlow : q ≤ 1 / (1 + Real.exp x) := by
      dsimp [q]
      rw [Real.exp_neg]
      have hp : 0 < Real.exp x := Real.exp_pos _
      field_simp
      linarith
    cases b with
    | true =>
      rw [htrue]
      exact hlow.trans (div_le_div_of_nonneg_right he (by positivity))
    | false =>
      have hc : bits i ⁻¹' ({false} : Set Bool) = (bits i ⁻¹' {true})ᶜ := by
        ext ω
        cases h : bits i ω <;> simp [h]
      rw [hc, measureReal_compl ((hmeas i) (measurableSet_singleton _)), probReal_univ, htrue]
      refine hlow.trans ?_
      have hp : 0 < 1 + Real.exp x := by positivity
      apply le_of_eq
      field_simp
      ring
  let word : Ω → (Fin n → Bool) := fun ω i => bits i ω
  have hword : Measurable word := measurable_pi_lambda _ hmeas
  have hatom (w : Fin n → Bool) :
      q ^ n ≤ P.real (word ⁻¹' {w}) := by
    have hevent : word ⁻¹' ({w} : Set (Fin n → Bool)) =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), bits i ⁻¹' {w i} := by
      ext ω
      simp [word, funext_iff]
    have hmass := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i => {w i}) (fun i _ => measurableSet_singleton _)
    rw [measureReal_def, hevent, hmass, ENNReal.toReal_prod]
    calc
      q ^ n = ∏ _ : Fin n, q := by simp
      _ ≤ ∏ i : Fin n, (P (bits i ⁻¹' {w i})).toReal :=
        Finset.prod_le_prod (fun i _ => hq) (fun i _ => hmarg i (w i))
  have hpow : q ^ n = Real.exp (-1) / 2 ^ n := by
    dsimp [q]
    rw [div_pow, ← Real.exp_nat_mul]
    congr 2
    dsimp [x]
    field_simp
  calc
    Real.exp (-1) * ((E.card : ℝ) / 2 ^ n) = ∑ _ ∈ E, q ^ n := by
      simp [hpow]
      ring
    _ ≤ ∑ w ∈ E, P.real (word ⁻¹' {w}) := Finset.sum_le_sum (fun w _ => hatom w)
    _ = P.real (word ⁻¹' (E : Set (Fin n → Bool))) :=
      sum_measureReal_preimage_singleton E (fun w _ => hword (measurableSet_singleton w))

theorem solution :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (bits : Fin n → Ω → Bool),
            (∀ i, Measurable (bits i)) → iIndepFun bits P →
            let e := Real.exp (1 / (n : ℝ))
            let m := (e - 1) / (e + 1)
            let σ := Real.sqrt (1 - m ^ 2)
            (∀ i, P.real {ω | bits i ω = true} = e / (1 + e)) →
            let centeredPrefix (j : Fin n) (ω : Ω) :=
              ∑ i : Fin n, if i ≤ j then (if bits i ω then (1 : ℝ) else -1) - m else 0
            δ ≤ P.real {ω | ∃ j : Fin n,
              C * σ * Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ) / δ)) ≤
                centeredPrefix j ω} := by
  classical
  obtain ⟨N₁, hfair⟩ := rrv63_fair
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  refine ⟨1 / 4, Real.exp (-1) / 2, by norm_num, by positivity, by linarith, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨N₂, hN₂, hcompare⟩ := rrv63_compare 1 δ (by norm_num) hδ (by linarith)
  refine ⟨max N₁ N₂, hN₂.trans (le_max_right ..), ?_⟩
  intro n hn Ω _ P _ bits hmeas hind e m σ hbias centeredPrefix
  let E := Finset.univ.filter (fun w : Fin n → Bool => ∃ j : Fin n,
    1 * Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ))) ≤
      ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0)
  have hn₁ : N₁ ≤ n := (le_max_left ..).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right ..).trans hn
  have hcount : (1 / 2 : ℝ) ≤ (E.card : ℝ) / 2 ^ n := hfair n hn₁
  have htrans := rrv63_transfer P n (by omega) bits hmeas hind hbias E
  calc
    δ ≤ Real.exp (-1) * (1 / 2) := by linarith
    _ ≤ Real.exp (-1) * ((E.card : ℝ) / 2 ^ n) :=
      mul_le_mul_of_nonneg_left hcount (Real.exp_pos _).le
    _ ≤ P.real {ω | (fun i => bits i ω) ∈ E} := htrans
    _ ≤ _ := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hω).2
      exact ⟨j, hcompare n hn₂ (fun i => bits i ω) j hj⟩
