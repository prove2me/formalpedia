-- Prove2me | solution 1 for RankAssort.SimpleLearn.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:45.486443+00:00
-- url     : https://prove2.me/submissions/76fd8d50-b500-4da7-8add-d7312d50100d

import Mathlib
import Definitions.hex_da.hex_16.Def_RankAssort_SimpleLearn_Model
import Definitions.hex_eb.hex_f8.Def_RankAssort_SimpleLearn_Supplement_Threshold

open RankAssort
open RankAssort.SimpleLearn
open RankAssort.SimpleLearn.Supplement

open MeasureTheory ProbabilityTheory

/-- Theorem 4 (p. 27). Customers `Z 0, Z 1, …` arrive i.i.d., each a type `θ ∼ D` with a
like-profile from the coupled first-click law. For every scan order of the products, the Threshold
Acceptance Algorithm (Algorithm 3) with `τmax = 1`, `τmin = ϵ/n` and `L = ⌈(n²/ϵ²) log(n/√δ)⌉`:
(1) on every realization consumes at most `(1 + ⌊log_{1+α}(n/ϵ)⌋)·n·L` customers;
(2) with probability at least `1 − δ` returns a ranking `π̃` with
`E[H(π̃)] ≥ E[H(π∗)]/(2 + α) − ϵ` for every full ranking `π∗`.
The proof's premise `log_{1+α}(n/ϵ) ≤ n` (p. 60) is a hypothesis. -/
theorem solution {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (D : Measure Θ)
    [IsProbabilityMeasure D] (τ : Θ → CustomerType n) (hτ : TypeMeasurable τ)
    (eps delta α : ℝ) (heps : 0 < eps) (hdelta : 0 < delta) (hα : 0 < α)
    (heps_le : eps / n ≤ 1)
    (hpremise : Real.logb (1 + α) (n / eps) ≤ n)
    (order : List (Fin n)) (horder : order.Perm (List.finRange n))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → Θ × (Fin n → Bool)) (hZmeas : ∀ s, Measurable (Z s))
    (hZindep : iIndepFun Z P) (hZlaw : ∀ s, P.map (Z s) = customerLaw D τ) :
    (∀ ω, (thresholdAcceptance τ eps delta α order (fun s => Z s ω)).used ≤
        (1 + ⌊Real.logb (1 + α) (n / eps)⌋₊) * n * sampleSize n eps delta) ∧
      ENNReal.ofReal (1 - delta) ≤
        P {ω | ∀ piStar : List (Fin n), piStar.Nodup → piStar.length = n →
                1 / (2 + α) * expHook D τ piStar - eps ≤
                  expHook D τ (thresholdAcceptance τ eps delta α order (fun s => Z s ω)).ranked} := by
                    have hlen : order.length = n := by rw [horder.length_eq, List.length_finRange]
                    have hstep : ∀ (obs : List (Fin n) → Fin n → ℕ → ℝ) (L : ℕ) (thr : ℝ) (st : TAState n)
                        (i : Fin n), (taStep obs L thr st i).used ≤ st.used + L := by
                      intro obs L thr st i
                      unfold taStep
                      split_ifs <;> simp
                    have hpass : ∀ (obs : List (Fin n) → Fin n → ℕ → ℝ) (L : ℕ) (thr : ℝ) (l : List (Fin n))
                        (st : TAState n), (l.foldl (taStep obs L thr) st).used ≤ st.used + l.length * L := by
                      intro obs L thr l
                      induction l with
                      | nil => intro st; simp
                      | cons a l ih =>
                        intro st
                        simp only [List.foldl_cons, List.length_cons]
                        have h1 := ih (taStep obs L thr st a)
                        have h2 := hstep obs L thr st a
                        nlinarith
                    have hpasses : ∀ (obs : List (Fin n) → Fin n → ℕ → ℝ) (L : ℕ) (a b c : ℝ) (k : ℕ),
                        (taPasses obs L a b c order k).used ≤ k * (n * L) := by
                      intro obs L a b c k
                      induction k with
                      | zero => simp [taPasses]
                      | succ k ih =>
                        simp only [taPasses]
                        split_ifs
                        · have := hpass obs L (a / (1 + c) ^ k) order (taPasses obs L a b c order k)
                          unfold taPass
                          rw [hlen] at this
                          nlinarith
                        · nlinarith
                    refine ⟨fun ω => ?_, ?_⟩
                    · unfold thresholdAcceptance taOutput
                      refine le_trans (hpasses _ _ _ _ _ _) ?_
                      unfold numPasses
                      rw [one_div_div]
                      apply le_of_eq; ring
                    · by_cases hd : 1 ≤ delta
                      · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
                      have hnil0 : ∀ θ, hookProb (τ θ) ([] : List (Fin n)) = 0 := by
                        intro θ; unfold hookProb; apply Finset.sum_eq_zero; intro c hc
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                        obtain ⟨j, _⟩ := hc
                        exact absurd j.2 (by simp [window])
                      have hE0 : expHook D τ ([] : List (Fin n)) = 0 := by
                        unfold expHook; simp [hnil0]
                      by_cases hn : n = 0
                      · subst hn
                        have hnil : ∀ l : List (Fin 0), l = [] := fun l => by
                          cases l with
                          | nil => rfl
                          | cons a _ => exact a.elim0
                        rw [show {ω | _} = Set.univ from Set.eq_univ_of_forall (fun ω => ?_)]
                        · rw [measure_univ]; exact ENNReal.ofReal_le_one.2 (by linarith)
                        · intro piStar _ _
                          rw [hnil piStar, hnil (thresholdAcceptance τ eps delta α order (fun s => Z s ω)).ranked, hE0]
                          linarith
                      classical
                      have hseq : ∀ (m : ℕ) (q : Fin m → (Fin m → Bool) → ℝ),
                          (∀ j c c', (∀ j', j' < j → c j' = c' j') → q j c = q j c') →
                          ∑ c, ∏ j, bern (q j c) (c j) = 1 := by
                        intro m
                        induction m with
                        | zero => intro q _; simp
                        | succ m ih =>
                          intro q hq
                          rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type_right]
                          rw [← ih (fun j c => q j.castSucc (Fin.snoc (α := fun _ => Bool) c false)) ?_]
                          · apply Finset.sum_congr rfl
                            intro c _
                            have h1 : ∀ b : Bool, (∏ j, bern (q j (Fin.snoc (α := fun _ => Bool) c b))
                                  (Fin.snoc (α := fun _ => Bool) c b j)) =
                                (∏ j : Fin m, bern (q j.castSucc (Fin.snoc (α := fun _ => Bool) c false)) (c j)) *
                                  bern (q (Fin.last m) (Fin.snoc (α := fun _ => Bool) c false)) b := by
                              intro b
                              rw [Fin.prod_univ_castSucc]
                              congr 1
                              · apply Finset.prod_congr rfl
                                intro j _
                                rw [hq j.castSucc (Fin.snoc (α := fun _ => Bool) c b)
                                  (Fin.snoc (α := fun _ => Bool) c false) ?_]
                                · simp
                                · intro j' hj'
                                  have : j' ≠ Fin.last m := (lt_of_lt_of_le hj' (Fin.le_last _)).ne
                                  obtain ⟨j'', rfl⟩ := Fin.exists_castSucc_eq.2 this
                                  simp
                              · rw [hq (Fin.last m) (Fin.snoc (α := fun _ => Bool) c b)
                                  (Fin.snoc (α := fun _ => Bool) c false) ?_]
                                · simp
                                · intro j' hj'
                                  obtain ⟨j'', rfl⟩ := Fin.exists_castSucc_eq.2 hj'.ne
                                  simp
                            have h2 : ∀ b : Bool, (Fin.snocEquiv (fun _ : Fin (m+1) => Bool)) (b, c) =
                                Fin.snoc (α := fun _ => Bool) c b := by intro b; rfl
                            simp only [h2, h1]
                            rw [← Finset.mul_sum]
                            simp [bern]
                          · intro j c c' h
                            apply hq
                            intro j' hj'
                            have : j' ≠ Fin.last m := (lt_of_lt_of_le hj' (Fin.le_last _)).ne
                            obtain ⟨j'', rfl⟩ := Fin.exists_castSucc_eq.2 this
                            simp only [Fin.snoc_castSucc]
                            exact h j'' (by simpa using hj')
                      have hlprod : ∀ (θ : CustomerType n) (S : Finset (Fin n)),
                          (∑ L : Fin n → Bool, if ∀ i ∈ S, L i = false then likeWeight θ L else 0) =
                            ∏ i ∈ S, (1 - θ.p i) := by
                        intro θ S
                        have h1 : ∀ L : Fin n → Bool, (if ∀ i ∈ S, L i = false then likeWeight θ L else 0) =
                            ∏ i, (if i ∈ S → L i = false then bern (θ.p i) (L i) else 0) := by
                          intro L
                          split_ifs with h
                          · unfold likeWeight
                            apply Finset.prod_congr rfl
                            intro i _
                            rw [if_pos (h i)]
                          · push Not at h
                            obtain ⟨i, hi, hL⟩ := h
                            symm
                            apply Finset.prod_eq_zero (Finset.mem_univ i)
                            rw [if_neg]
                            intro h'
                            exact hL (h' hi)
                        simp only [h1]
                        have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
                          (fun i b => if i ∈ S → b = false then bern (θ.p i) b else 0)
                        rw [Fintype.piFinset_univ] at h2
                        rw [← h2, ← Finset.prod_subset (Finset.subset_univ S)]
                        · apply Finset.prod_congr rfl
                          intro i hi
                          simp [hi, bern]
                        · intro i _ hi
                          simp [hi, bern]
                      have hltot : ∀ (θ : CustomerType n), ∑ L : Fin n → Bool, likeWeight θ L = 1 := by
                        intro θ
                        have := hlprod θ ∅
                        simpa using this
                      have hlnn : ∀ (θ : CustomerType n) (L : Fin n → Bool), 0 ≤ likeWeight θ L := by
                        intro θ L
                        unfold likeWeight
                        apply Finset.prod_nonneg
                        intro i _
                        unfold bern
                        have := θ.p_nonneg i
                        have := θ.p_le_one i
                        split_ifs <;> linarith
                      have hhook : ∀ (θ : CustomerType n) (l : List (Fin n)), l.Nodup →
                          hookProb θ l = ∑ L : Fin n → Bool,
                            if ∃ x ∈ l.take θ.k, L x = true then likeWeight θ L else 0 := by
                        intro θ l hl
                        have hmem : ∀ x, x ∈ l.take θ.k ↔ ∃ j, windowGet θ l j = x := by
                          intro x
                          rw [List.mem_take_iff_getElem]
                          constructor
                          · rintro ⟨j, hj, rfl⟩
                            exact ⟨⟨j, hj⟩, rfl⟩
                          · rintro ⟨j, rfl⟩
                            exact ⟨j.1, j.2, rfl⟩
                        have hinj : Function.Injective (windowGet θ l) := by
                          intro a b hab
                          have := List.nodup_iff_injective_get.1 hl hab
                          ext
                          simpa using this
                        have hR : ∀ L : Fin n → Bool, (if ∃ x ∈ l.take θ.k, L x = true then likeWeight θ L else 0) =
                            likeWeight θ L - (if ∀ i ∈ Finset.univ.image (windowGet θ l), L i = false
                              then likeWeight θ L else 0) := by
                          intro L
                          by_cases h : ∃ x ∈ l.take θ.k, L x = true
                          · rw [if_pos h, if_neg, sub_zero]
                            obtain ⟨x, hx, hL⟩ := h
                            intro h'
                            obtain ⟨j, hj⟩ := (hmem x).1 hx
                            have := h' x (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
                            rw [hL] at this
                            exact absurd this (by simp)
                          · rw [if_neg h, if_pos, sub_self]
                            intro x hx
                            obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hx
                            by_contra hc
                            exact h ⟨x, (hmem x).2 ⟨j, hj⟩, by simpa using hc⟩
                        simp only [hR]
                        rw [Finset.sum_sub_distrib, hltot, hlprod, Finset.prod_image (fun a _ b _ h => hinj h)]
                        have hs := hseq (window θ l) (fun j c => θ.p (windowGet θ l j) +
                          θ.f (windowGet θ l j) (clickedBefore θ l c j)) (by
                            intro j c c' h
                            have : clickedBefore θ l c j = clickedBefore θ l c' j := by
                              unfold clickedBefore
                              congr 1
                              apply Finset.filter_congr
                              intro j' _
                              constructor
                              · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h j' h1]; exact h2⟩
                              · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h j' h1]; exact h2⟩
                            simp only [this])
                        have hs' : ∑ c, clickWeight θ l c = 1 := hs
                        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                          (fun c : Fin (window θ l) → Bool => ∃ j, c j = true)] at hs'
                        have hz : ∑ c ∈ Finset.univ.filter (fun c : Fin (window θ l) → Bool => ¬ ∃ j, c j = true),
                            clickWeight θ l c = ∏ j, (1 - θ.p (windowGet θ l j)) := by
                          rw [Finset.sum_eq_single (fun _ => false)]
                          · unfold clickWeight
                            apply Finset.prod_congr rfl
                            intro j _
                            have : clickedBefore θ l (fun _ => false) j = ∅ := by
                              simp [clickedBefore]
                            rw [this, θ.f_empty]
                            simp [bern]
                          · intro c hc hne
                            exfalso
                            apply hne
                            funext j
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hc
                            simpa using hc j
                          · intro h
                            exfalso
                            apply h
                            simp
                        rw [hz] at hs'
                        unfold hookProb
                        linarith
                      obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → ℕ × (Fin n → Bool),
                          ∀ s ω, Y s ω = ((τ (Z s ω).1).k, (Z s ω).2) := ⟨_, fun _ _ => rfl⟩
                      have hdisc : ∀ A : Set (ℕ × (Fin n → Bool)), MeasurableSet A :=
                        fun A => (Set.to_countable A).measurableSet
                      have hkm : Measurable (fun z : Θ × (Fin n → Bool) => ((τ z.1).k, z.2)) :=
                        (hτ.2.2.comp measurable_fst).prodMk measurable_snd
                      have hYeq : ∀ s, Y s = (fun z : Θ × (Fin n → Bool) => ((τ z.1).k, z.2)) ∘ Z s :=
                        fun s => funext fun ω => hY s ω
                      have hYm : ∀ s, Measurable (Y s) := by
                        intro s; rw [hYeq s]; exact hkm.comp (hZmeas s)
                      have hYind : iIndepFun Y P := by
                        have := hZindep.comp (fun _ => (fun z : Θ × (Fin n → Bool) => ((τ z.1).k, z.2))) (fun _ => hkm)
                        convert this using 1
                        funext s
                        exact hYeq s
                      have hlm : ∀ L : Fin n → Bool, Measurable (fun θ => likeWeight (τ θ) L) := by
                        intro L
                        unfold likeWeight
                        apply Finset.measurable_prod
                        intro i _
                        unfold bern
                        by_cases h : L i = true
                        · simp only [h, if_true]; exact hτ.1 i
                        · simp only [h]; exact measurable_const.sub (hτ.1 i)
                      have hl1 : ∀ (θ : CustomerType n) (L : Fin n → Bool), likeWeight θ L ≤ 1 := by
                        intro θ L
                        rw [← hltot θ]
                        exact Finset.single_le_sum (fun L _ => hlnn θ L) (Finset.mem_univ L)
                      have hli : ∀ L : Fin n → Bool, Integrable (fun θ => likeWeight (τ θ) L) D := by
                        intro L
                        apply Integrable.of_bound (hlm L).aestronglyMeasurable 1
                        refine Filter.Eventually.of_forall fun θ => ?_
                        rw [Real.norm_of_nonneg (hlnn _ _)]
                        exact hl1 _ _
                      have hslice : ∀ (A : Set (ℕ × (Fin n → Bool))) (L : Fin n → Bool),
                          MeasurableSet {θ | ((τ θ).k, L) ∈ A} := by
                        intro A L
                        exact (hτ.2.2.prodMk measurable_const) (hdisc A)
                      have hYlaw : ∀ s (A : Set (ℕ × (Fin n → Bool))), P.real {ω | Y s ω ∈ A} =
                          ∑ L, ∫ θ, (if ((τ θ).k, L) ∈ A then likeWeight (τ θ) L else 0) ∂D := by
                        intro s A
                        have h1 : P {ω | Y s ω ∈ A} =
                            customerLaw D τ ((fun z : Θ × (Fin n → Bool) => ((τ z.1).k, z.2)) ⁻¹' A) := by
                          rw [← hZlaw s, Measure.map_apply (hZmeas s) (hkm (hdisc A))]
                          congr 1
                          ext ω
                          simp [hY]
                        rw [measureReal_def, h1]
                        unfold customerLaw
                        rw [Measure.finsetSum_apply, ENNReal.toReal_sum]
                        · apply Finset.sum_congr rfl
                          intro L _
                          rw [Measure.prod_dirac, Measure.map_apply measurable_prodMk_right (hkm (hdisc A))]
                          have h2 : (fun x : Θ => (x, L)) ⁻¹' ((fun z : Θ × (Fin n → Bool) => ((τ z.1).k, z.2)) ⁻¹' A)
                            = {θ | ((τ θ).k, L) ∈ A} := rfl
                          rw [h2, withDensity_apply _ (hslice A L), ← ofReal_integral_eq_lintegral_ofReal
                            (hli L).integrableOn (Filter.Eventually.of_forall fun θ => hlnn _ _),
                            ENNReal.toReal_ofReal (integral_nonneg fun θ => hlnn _ _),
                            ← integral_indicator (hslice A L)]
                          rfl
                        · intro L _
                          rw [Measure.prod_dirac, Measure.map_apply measurable_prodMk_right (hkm (hdisc A))]
                          have h2 : (fun x : Θ => (x, L)) ⁻¹' ((fun z : Θ × (Fin n → Bool) => ((τ z.1).k, z.2)) ⁻¹' A)
                            = {θ | ((τ θ).k, L) ∈ A} := rfl
                          rw [h2, withDensity_apply _ (hslice A L), ← ofReal_integral_eq_lintegral_ofReal
                            (hli L).integrableOn (Filter.Eventually.of_forall fun θ => hlnn _ _)]
                          exact ENNReal.ofReal_ne_top
                      have hH : ∀ l : List (Fin n), l.Nodup → expHook D τ l =
                          P.real {ω | ∃ x ∈ l.take (Y 0 ω).1, (Y 0 ω).2 x = true} := by
                        intro l hl
                        have := hYlaw 0 {y | ∃ x ∈ l.take y.1, y.2 x = true}
                        simp only [Set.mem_ofPred_eq] at this
                        rw [this]
                        unfold expHook
                        simp only [hhook _ l hl]
                        rw [integral_finsetSum]
                        · apply Finset.sum_congr rfl
                          intro L _
                          congr!
                        intro L _
                        refine ((hli L).indicator (hslice {y | ∃ x ∈ l.take y.1, y.2 x = true} L)).congr
                          (Filter.Eventually.of_forall fun θ => ?_)
                        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
                      -- identical distribution
                      have hYid : ∀ s (A : Set (ℕ × (Fin n → Bool))),
                          P.real {ω | Y s ω ∈ A} = P.real {ω | Y 0 ω ∈ A} := by
                        intro s A; rw [hYlaw, hYlaw]
                      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = eps / n := ⟨_, rfl⟩
                      obtain ⟨LL, hLL⟩ : ∃ LL : ℕ, LL = sampleSize n eps delta := ⟨_, rfl⟩
                      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
                      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
                      have htpos : 0 < t := by rw [ht]; positivity
                      have hlogpos : 0 < Real.log (n / Real.sqrt delta) := by
                        apply Real.log_pos
                        rw [one_lt_div (Real.sqrt_pos.2 hdelta)]
                        have : Real.sqrt delta < 1 := by
                          rw [Real.sqrt_lt' one_pos]; linarith
                        linarith
                      have hLt : Real.log (n / Real.sqrt delta) ≤ LL * t ^ 2 := by
                        have h1 : ((n : ℝ) ^ 2 / eps ^ 2) * Real.log (n / Real.sqrt delta) ≤ LL := by
                          rw [hLL]; exact Nat.le_ceil _
                        have h2 : Real.log (n / Real.sqrt delta) =
                            ((n : ℝ) ^ 2 / eps ^ 2) * Real.log (n / Real.sqrt delta) * t ^ 2 := by
                          rw [ht]; field_simp
                        rw [h2]
                        exact mul_le_mul_of_nonneg_right h1 (by positivity)
                      have hLpos : (0 : ℝ) < LL := by
                        by_contra h
                        have : (LL : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
                        rw [this] at hLt
                        linarith
                      have hexp : Real.exp (-2 * (LL * t ^ 2)) ≤ delta / n ^ 2 := by
                        calc Real.exp (-2 * (LL * t ^ 2)) ≤ Real.exp (-2 * Real.log (n / Real.sqrt delta)) := by
                              apply Real.exp_le_exp.2; linarith
                          _ = delta / n ^ 2 := by
                              have h0 : 0 < (n : ℝ) / Real.sqrt delta := div_pos hnpos (Real.sqrt_pos.2 hdelta)
                              rw [show -2 * Real.log (n / Real.sqrt delta) =
                                -(Real.log (n / Real.sqrt delta) + Real.log (n / Real.sqrt delta)) by ring,
                                Real.exp_neg, Real.exp_add, Real.exp_log h0]
                              have h1 := Real.mul_self_sqrt hdelta.le
                              have h2 := Real.sqrt_pos.2 hdelta
                              field_simp
                              nlinarith
                      have hhoef : ∀ (g : ℕ × (Fin n → Bool) → ℝ) (a : ℝ), (∀ y, g y ∈ Set.Icc a (a + 1)) → ∀ u : ℕ,
                          P.real {ω | LL * t ≤ ∑ s ∈ Finset.range LL, (g (Y (u + s) ω) - ∫ ω, g (Y (u + s) ω) ∂P)} ≤
                            delta / n ^ 2 := by
                        intro g a hg u
                        have hgm : Measurable g := fun A _ => hdisc _
                        have hind : iIndepFun (fun s ω => g (Y (u + s) ω) - ∫ ω, g (Y (u + s) ω) ∂P) P := by
                          have h1 := (hYind.precomp (g := fun s => u + s) (fun a b h => by simpa using h)).comp
                            (fun s y => g y - ∫ ω, g (Y (u + s) ω) ∂P) (fun s => hgm.sub_const _)
                          exact h1
                        have hsub : ∀ s < LL, HasSubgaussianMGF
                            (fun ω => g (Y (u + s) ω) - ∫ ω, g (Y (u + s) ω) ∂P) ((‖(a + 1) - a‖₊ / 2) ^ 2) P := by
                          intro s _
                          exact hasSubgaussianMGF_of_mem_Icc (hgm.comp (hYm _)).aemeasurable
                            (Filter.Eventually.of_forall fun ω => hg _)
                        have := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind hsub
                          (ε := LL * t) (by positivity)
                        refine this.trans (le_trans (le_of_eq ?_) hexp)
                        congr 1
                        simp only [add_sub_cancel_left, nnnorm_one]
                        push_cast
                        field_simp
                      -- first click event
                      obtain ⟨fc, hfc⟩ : ∃ fc : List (Fin n) → Fin n → ℕ × (Fin n → Bool) → Prop,
                          ∀ σ i y, fc σ i y ↔ ((∀ x ∈ σ, y.2 x = false) ∧ σ.length < y.1 ∧ y.2 i = true) :=
                        ⟨_, fun _ _ _ => Iff.rfl⟩
                      have hfcl : ∀ (θ : CustomerType n) σ i L, firstClick θ σ i L ↔ fc σ i (θ.k, L) := by
                        intro θ σ i L
                        rw [hfc]
                        unfold firstClick noClickTop clicksAt
                        constructor
                        · rintro ⟨h1, hr, h2, h3⟩
                          refine ⟨fun x hx => ?_, h2, by simpa using h3⟩
                          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
                          have := h1 j (by simp; omega) hj (by omega)
                          simpa [List.getElem_append_left hj] using this
                        · rintro ⟨h1, h2, h3⟩
                          refine ⟨fun j hj hj1 hj2 => ?_, by simp, h2, by simpa using h3⟩
                          simp only [List.get_eq_getElem, List.getElem_append_left hj1]
                          exact h1 _ (List.getElem_mem hj1)
                      obtain ⟨μ, hμ⟩ : ∃ μ : List (Fin n) → Fin n → ℝ,
                          ∀ σ i, μ σ i = P.real {ω | fc σ i (Y 0 ω)} := ⟨_, fun _ _ => rfl⟩
                      obtain ⟨g, hg⟩ : ∃ g : List (Fin n) → Fin n → ℕ × (Fin n → Bool) → ℝ,
                          ∀ σ i y, g σ i y = if fc σ i y then 1 else 0 := ⟨_, fun _ _ _ => rfl⟩
                      have hgint : ∀ σ i s, ∫ ω, g σ i (Y s ω) ∂P = μ σ i := by
                        intro σ i s
                        have h1 : (fun ω => g σ i (Y s ω)) = Set.indicator (Y s ⁻¹' {y | fc σ i y}) 1 := by
                          funext ω
                          simp [hg, Set.indicator_apply]
                        rw [h1, integral_indicator_one (hYm s (hdisc _)), hμ]
                        exact hYid s {y | fc σ i y}
                      have hdev1 : ∀ σ i u, P.real {ω | LL * t ≤
                          ∑ s ∈ Finset.range LL, (g σ i (Y (u + s) ω) - μ σ i)} ≤ delta / n ^ 2 := by
                        intro σ i u
                        have := hhoef (g σ i) 0 (fun y => by rw [hg]; split_ifs <;> simp) u
                        simpa only [hgint] using this
                      have hdev2 : ∀ σ i u, P.real {ω | LL * t ≤
                          ∑ s ∈ Finset.range LL, (μ σ i - g σ i (Y (u + s) ω))} ≤ delta / n ^ 2 := by
                        intro σ i u
                        have := hhoef (fun y => - g σ i y) (-1) (fun y => by rw [hg]; split_ifs <;> simp) u
                        simp only [integral_neg, hgint] at this
                        convert this using 6
                        ring
                      -- test goodness
                      obtain ⟨obs, hobs⟩ : ∃ obs : (ℕ → ℕ × (Fin n → Bool)) → List (Fin n) → Fin n → ℕ → ℝ,
                          ∀ y σ i s, obs y σ i s = g σ i (y s) := ⟨_, fun _ _ _ _ => rfl⟩
                      obtain ⟨bad, hbad⟩ : ∃ bad : (ℕ → ℕ × (Fin n → Bool)) → ℝ → List (Fin n) → ℕ → Fin n → Prop,
                          ∀ y v σ u i, bad y v σ u i ↔
                            ((v ≤ (∑ s ∈ Finset.range LL, obs y σ i (u + s)) / LL ∧ μ σ i < v - t) ∨
                             ((∑ s ∈ Finset.range LL, obs y σ i (u + s)) / LL < v ∧ v + t < μ σ i)) :=
                        ⟨_, fun _ _ _ _ _ => Iff.rfl⟩
                      have hbadP : ∀ v σ u i, P.real {ω | bad (fun s => Y s ω) v σ u i} ≤ delta / n ^ 2 := by
                        intro v σ u i
                        by_cases hc : μ σ i < v - t
                        · refine le_trans (measureReal_mono ?_) (hdev1 σ i u)
                          intro ω hω
                          simp only [Set.mem_ofPred_eq, hbad, hobs] at hω ⊢
                          rw [Finset.sum_sub_distrib]
                          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                          rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
                          · rw [le_div_iff₀ hLpos] at h1
                            nlinarith
                          · linarith
                        · refine le_trans (measureReal_mono ?_) (hdev2 σ i u)
                          intro ω hω
                          simp only [Set.mem_ofPred_eq, hbad, hobs] at hω ⊢
                          rw [Finset.sum_sub_distrib]
                          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                          rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
                          · exact absurd h2 hc
                          · rw [div_lt_iff₀ hLpos] at h1
                            nlinarith
                      -- stopping property
                      obtain ⟨Stop, hStop⟩ : ∃ Stop : ((ℕ → ℕ × (Fin n → Bool)) → TAState n) → Prop,
                          ∀ S, Stop S ↔ ∀ y y', (∀ s < (S y).used, y s = y' s) → S y = S y' :=
                        ⟨_, fun _ => Iff.rfl⟩
                      have hstopstep : ∀ S v i, Stop S → Stop (fun y => taStep (obs y) LL v (S y) i) := by
                        intro S v i hS
                        rw [hStop] at hS ⊢
                        intro y y' h
                        have h1 : S y = S y' := hS y y' fun s hs => h s (lt_of_lt_of_le hs (by
                          show (S y).used ≤ (taStep (obs y) LL v (S y) i).used
                          unfold taStep; split_ifs <;> simp))
                        show taStep (obs y) LL v (S y) i = taStep (obs y') LL v (S y') i
                        rw [← h1]
                        unfold taStep
                        by_cases hi : i ∈ (S y).ranked
                        · simp only [hi, if_true]
                        · have h2 : ∀ s ∈ Finset.range LL, obs y (S y).ranked i ((S y).used + s) =
                              obs y' (S y).ranked i ((S y).used + s) := by
                            intro s hs
                            rw [hobs, hobs, h]
                            have : (taStep (obs y) LL v (S y) i).used = (S y).used + LL := by
                              unfold taStep; rw [if_neg hi]; split_ifs <;> rfl
                            rw [this]
                            have := Finset.mem_range.1 hs
                            omega
                          rw [Finset.sum_congr rfl h2]
                      have hstopfold : ∀ v (l : List (Fin n)) S, Stop S →
                          Stop (fun y => l.foldl (taStep (obs y) LL v) (S y)) := by
                        intro v l
                        induction l with
                        | nil => intro S hS; exact hS
                        | cons a l ih => intro S hS; exact ih _ (hstopstep S v a hS)
                      have hstoppasses : ∀ k, Stop (fun y => taPasses (obs y) LL 1 t α order k) := by
                        intro k
                        induction k with
                        | zero => rw [hStop]; intro y y' _; rfl
                        | succ k ih =>
                          have h1 := hstopfold (1 / (1 + α) ^ k) order _ ih
                          rw [hStop] at ih h1 ⊢
                          intro y y' h
                          simp only [taPasses, taPass] at h ⊢
                          by_cases hc : t ≤ 1 / (1 + α) ^ k ∧ (taPasses (obs y) LL 1 t α order k).ranked.length < n
                          · rw [if_pos hc] at h ⊢
                            have h0 : taPasses (obs y) LL 1 t α order k = taPasses (obs y') LL 1 t α order k := by
                              apply ih
                              intro s hs
                              apply h
                              refine lt_of_lt_of_le hs ?_
                              generalize taPasses (obs y) LL 1 t α order k = st
                              clear * -
                              induction order generalizing st with
                              | nil => simp
                              | cons a l ih =>
                                rw [List.foldl_cons]
                                refine le_trans ?_ (ih _)
                                unfold taStep; split_ifs <;> simp
                            rw [if_pos (h0 ▸ hc)]
                            exact h1 y y' h
                          · rw [if_neg hc] at h ⊢
                            have h0 := ih y y' h
                            try simp only at h0
                            rw [if_neg (h0 ▸ hc)]
                            exact h0
                      -- probability of a bad adaptive test
                      have hprob : ∀ S v i, Stop S → P {ω | bad (fun s => Y s ω) v (S (fun s => Y s ω)).ranked
                          (S (fun s => Y s ω)).used i} ≤ ENNReal.ofReal (delta / n ^ 2) := by
                        intro S v i hS
                        rw [hStop] at hS
                        obtain ⟨ext, hext⟩ : ∃ ext : ∀ T : Finset ℕ, ({a // a ∈ T} → ℕ × (Fin n → Bool)) →
                            ℕ → ℕ × (Fin n → Bool), ∀ T x s, ext T x s = if h : s ∈ T then x ⟨s, h⟩ else (0, fun _ => false) :=
                          ⟨_, fun _ _ _ => rfl⟩
                        have hdisc2 : ∀ (T : Finset ℕ) (A : Set ({a // a ∈ T} → ℕ × (Fin n → Bool))), MeasurableSet A :=
                          fun T A => (Set.to_countable A).measurableSet
                        have hresm : ∀ T : Finset ℕ, Measurable (fun ω (j : {a // a ∈ T}) => Y j ω) :=
                          fun T => measurable_pi_lambda _ fun j => hYm j
                        have hEv : ∀ σ u, {ω | S (fun s => Y s ω) = ⟨σ, u⟩} =
                            (fun ω (j : {a // a ∈ Finset.range u}) => Y j ω) ⁻¹' {x | S (ext _ x) = ⟨σ, u⟩} := by
                          intro σ u
                          ext ω
                          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
                          have hag : ∀ s < u, Y s ω = ext (Finset.range u) (fun j => Y j ω) s := by
                            intro s hs
                            rw [hext, dif_pos (Finset.mem_range.2 hs)]
                          constructor
                          · intro h
                            rw [← hS (fun s => Y s ω) _ ?_, h]
                            rw [h]; exact hag
                          · intro h
                            rw [← hS (ext (Finset.range u) (fun j => Y j ω)) _ ?_, h]
                            rw [h]; exact fun s hs => (hag s hs).symm
                        have hBv : ∀ σ u, {ω | bad (fun s => Y s ω) v σ u i} =
                            (fun ω (j : {a // a ∈ Finset.Ico u (u + LL)}) => Y j ω) ⁻¹'
                              {x | bad (ext _ x) v σ u i} := by
                          intro σ u
                          ext ω
                          simp only [Set.mem_ofPred_eq, Set.mem_preimage, hbad, hobs]
                          have : ∑ s ∈ Finset.range LL, g σ i (Y (u + s) ω) = ∑ s ∈ Finset.range LL,
                              g σ i (ext (Finset.Ico u (u + LL)) (fun j => Y j ω) (u + s)) := by
                            apply Finset.sum_congr rfl
                            intro s hs
                            rw [hext, dif_pos (by rw [Finset.mem_Ico]; have := Finset.mem_range.1 hs; omega)]
                          rw [this]
                        have hindep : ∀ σ u, P ({ω | S (fun s => Y s ω) = ⟨σ, u⟩} ∩
                            {ω | bad (fun s => Y s ω) v σ u i}) =
                            P {ω | S (fun s => Y s ω) = ⟨σ, u⟩} * P {ω | bad (fun s => Y s ω) v σ u i} := by
                          intro σ u
                          have h1 := hYind.indepFun_finset (Finset.range u) (Finset.Ico u (u + LL)) (by
                            rw [Finset.disjoint_left]
                            intro a ha hb
                            rw [Finset.mem_range] at ha
                            rw [Finset.mem_Ico] at hb
                            omega) hYm
                          rw [hEv, hBv]
                          exact h1.measure_inter_preimage_eq_mul _ _ (hdisc2 _ _) (hdisc2 _ _)
                        have hEm : ∀ q : List (Fin n) × ℕ, MeasurableSet {ω | S (fun s => Y s ω) = ⟨q.1, q.2⟩} := by
                          intro q
                          rw [hEv]
                          exact hresm _ (hdisc2 _ _)
                        calc P {ω | bad (fun s => Y s ω) v (S (fun s => Y s ω)).ranked (S (fun s => Y s ω)).used i}
                            ≤ P (⋃ q : List (Fin n) × ℕ, ({ω | S (fun s => Y s ω) = ⟨q.1, q.2⟩} ∩
                                {ω | bad (fun s => Y s ω) v q.1 q.2 i})) := by
                              apply measure_mono
                              intro ω hω
                              rw [Set.mem_iUnion]
                              exact ⟨((S (fun s => Y s ω)).ranked, (S (fun s => Y s ω)).used), rfl, hω⟩
                          _ ≤ ∑' q : List (Fin n) × ℕ, P ({ω | S (fun s => Y s ω) = ⟨q.1, q.2⟩} ∩
                                {ω | bad (fun s => Y s ω) v q.1 q.2 i}) := measure_iUnion_le _
                          _ ≤ ∑' q : List (Fin n) × ℕ, P {ω | S (fun s => Y s ω) = ⟨q.1, q.2⟩} *
                                ENNReal.ofReal (delta / n ^ 2) := by
                              apply ENNReal.tsum_le_tsum
                              intro q
                              rw [hindep]
                              apply mul_le_mul_right
                              rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
                              exact ENNReal.ofReal_le_ofReal (hbadP v q.1 q.2 i)
                          _ = (∑' q : List (Fin n) × ℕ, P {ω | S (fun s => Y s ω) = ⟨q.1, q.2⟩}) *
                                ENNReal.ofReal (delta / n ^ 2) := ENNReal.tsum_mul_right
                          _ ≤ 1 * ENNReal.ofReal (delta / n ^ 2) := by
                              apply mul_le_mul_left
                              refine le_trans (tsum_meas_le_meas_iUnion_of_disjoint P hEm ?_) prob_le_one
                              intro q q' hq
                              rw [Function.onFun, Set.disjoint_left]
                              intro ω h1 h2
                              simp only [Set.mem_ofPred_eq] at h1 h2
                              rw [h1] at h2
                              apply hq
                              injection h2 with h3 h4
                              exact Prod.ext h3 h4
                          _ = ENNReal.ofReal (delta / n ^ 2) := one_mul _
                      obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
                      have hμ0 : ∀ σ i, 0 ≤ μ σ i := fun σ i => by rw [hμ]; exact measureReal_nonneg
                      have hμ1 : ∀ σ i, μ σ i ≤ 1 := fun σ i => by rw [hμ]; exact measureReal_le_one
                      have hμmono : ∀ σ i j, μ (σ ++ [i]) j ≤ μ σ j := by
                        intro σ i j
                        rw [hμ, hμ]
                        refine measureReal_mono ?_
                        intro ω hω
                        simp only [Set.mem_ofPred_eq, hfc] at hω ⊢
                        refine ⟨fun x hx => hω.1 x (List.mem_append_left _ hx), ?_, hω.2.2⟩
                        have := hω.2.1
                        simp only [List.length_append, List.length_singleton] at this
                        omega
                      have hHadd : ∀ (l : List (Fin n)) (i : Fin n), (l ++ [i]).Nodup →
                          expHook D τ (l ++ [i]) = expHook D τ l + μ l i := by
                        intro l i hl
                        have hl' : l.Nodup := (List.nodup_append.1 hl).1
                        rw [hH _ hl, hH _ hl', hμ, ← measureReal_union]
                        · congr 1
                          ext ω
                          simp only [Set.mem_ofPred_eq, Set.mem_union, hfc]
                          generalize Y 0 ω = y
                          constructor
                          · rintro ⟨x, hx, hL⟩
                            by_cases h : ∃ x ∈ l.take y.1, y.2 x = true
                            · exact Or.inl h
                            · right
                              rw [List.take_append, List.mem_append] at hx
                              rcases hx with hx | hx
                              · exact absurd ⟨x, hx, hL⟩ h
                              · have hlt : l.length < y.1 := by
                                  by_contra hc
                                  rw [show y.1 - l.length = 0 by omega] at hx
                                  simp at hx
                                have hxi : x = i := by
                                  have := List.mem_of_mem_take hx
                                  simpa using this
                                subst hxi
                                refine ⟨fun z hz => ?_, hlt, hL⟩
                                by_contra hc
                                apply h
                                refine ⟨z, ?_, by simpa using hc⟩
                                rw [List.take_of_length_le hlt.le]
                                exact hz
                          · rintro (⟨x, hx, hL⟩ | ⟨h1, h2, h3⟩)
                            · refine ⟨x, ?_, hL⟩
                              rw [List.take_append, List.mem_append]
                              exact Or.inl hx
                            · refine ⟨i, ?_, h3⟩
                              rw [List.take_of_length_le (by simp; omega)]
                              simp
                        · rw [Set.disjoint_left]
                          intro ω h1 h2
                          simp only [Set.mem_ofPred_eq, hfc] at h1 h2
                          obtain ⟨x, hx, hL⟩ := h1
                          have := h2.1 x (List.mem_of_mem_take hx)
                          rw [this] at hL
                          exact absurd hL (by simp)
                        · exact hYm 0 (hdisc {y | fc l i y})
                      have hHsum : ∀ l : List (Fin n), l.Nodup → expHook D τ l =
                          ∑ r ∈ Finset.range l.length, μ (l.take r) (l.getD r i0) := by
                        intro l
                        induction l using List.reverseRecOn with
                        | nil => intro _; simpa using hE0
                        | append_singleton l a ih =>
                          intro hl
                          rw [hHadd l a hl, ih (List.nodup_append.1 hl).1, List.length_append, List.length_singleton,
                            Finset.sum_range_succ]
                          congr 1
                          · apply Finset.sum_congr rfl
                            intro r hr
                            have hr' := Finset.mem_range.1 hr
                            rw [List.take_append_of_le_length hr'.le, List.getD_append _ _ _ _ hr']
                          · simp
                      have hcmp : ∀ pS pT : List (Fin n), pS.Nodup → pS.length = n → pT.Nodup →
                          expHook D τ pS ≤ expHook D τ pT + ∑ r ∈ Finset.range n,
                            (if pS.getD r i0 ∈ pT.take r then 0 else μ (pT.take r) (pS.getD r i0)) := by
                        intro pS pT hS hSn hT
                        rw [hH _ hS, hH _ hT]
                        have hsum : ∑ r ∈ Finset.range n,
                            (if pS.getD r i0 ∈ pT.take r then 0 else μ (pT.take r) (pS.getD r i0)) =
                            ∑ r ∈ (Finset.range n).filter (fun r => pS.getD r i0 ∉ pT.take r),
                              P.real {ω | fc (pT.take r) (pS.getD r i0) (Y 0 ω)} := by
                          rw [Finset.sum_filter]
                          apply Finset.sum_congr rfl
                          intro r _
                          by_cases h : pS.getD r i0 ∈ pT.take r
                          · rw [if_pos h, if_neg (not_not.2 h)]
                          · rw [if_neg h, if_pos h, hμ]
                        rw [hsum]
                        refine le_trans ?_ (add_le_add_right (measureReal_biUnion_finset_le _ _) _)
                        refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
                        intro ω hω
                        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, hfc, Finset.mem_filter,
                          Finset.mem_range] at hω ⊢
                        generalize Y 0 ω = y at hω ⊢
                        by_cases h : ∃ x ∈ pT.take y.1, y.2 x = true
                        · exact Or.inl h
                        · right
                          obtain ⟨x, hx, hL⟩ := hω
                          rw [List.mem_take_iff_getElem] at hx
                          obtain ⟨r, hr, rfl⟩ := hx
                          rw [lt_min_iff] at hr
                          have hgd : pS.getD r i0 = pS[r]'hr.2 := by
                            rw [List.getD_eq_getElem _ _ hr.2]
                          have hno : ∀ z ∈ pT.take r, y.2 z = false := by
                            intro z hz
                            by_contra hc
                            apply h
                            refine ⟨z, ?_, by simpa using hc⟩
                            exact (List.take_subset_take_left pT hr.1.le) hz
                          refine ⟨r, ⟨by omega, ?_⟩, hno, ?_, ?_⟩
                          · intro hc
                            have := hno _ hc
                            rw [hgd, hL] at this
                            exact absurd this (by simp)
                          · rw [List.length_take]
                            exact lt_of_le_of_lt (min_le_left _ _) hr.1
                          · rw [hgd, hL]
                      -- invariant
                      obtain ⟨Inv, hInv⟩ : ∃ Inv : List (Fin n) → ℝ → Prop, ∀ σ v, Inv σ v ↔
                          (σ.Nodup ∧ (∀ r < σ.length, ∀ j, j ∉ σ.take r →
                            μ (σ.take r) j ≤ (1 + α) * (μ (σ.take r) (σ.getD r i0) + t) + t) ∧
                            ∀ j, j ∉ σ → μ σ j ≤ (1 + α) * v + t) := ⟨_, fun _ _ => Iff.rfl⟩
                      have hInvStep : ∀ σ v i, Inv σ v → i ∉ σ → v - t ≤ μ σ i → Inv (σ ++ [i]) v := by
                        intro σ v i h hi hv
                        rw [hInv] at h ⊢
                        obtain ⟨h1, h2, h3⟩ := h
                        refine ⟨?_, ?_, ?_⟩
                        · rw [List.nodup_append]
                          refine ⟨h1, by simp, ?_⟩
                          intro a ha b hb
                          rw [List.mem_singleton] at hb
                          subst hb
                          rintro rfl
                          exact hi ha
                        · intro r hr j hj
                          simp only [List.length_append, List.length_singleton] at hr
                          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr' | rfl
                          · rw [List.take_append_of_le_length hr'.le] at hj ⊢
                            rw [List.getD_append _ _ _ _ hr']
                            exact h2 r hr' j hj
                          · rw [List.take_left] at hj ⊢
                            have hgd : (σ ++ [i]).getD σ.length i0 = i := by simp
                            rw [hgd]
                            refine (h3 j hj).trans ?_
                            have : v ≤ μ σ i + t := by linarith
                            have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + α)
                            linarith
                        · intro j hj
                          rw [List.mem_append, not_or] at hj
                          exact (hμmono σ i j).trans (h3 j hj.1)
                      have hInvFree : ∀ y thr v, v ≤ t → ∀ (l : List (Fin n)) (st : TAState n), Inv st.ranked v →
                          Inv (l.foldl (taStep (obs y) LL thr) st).ranked v := by
                        intro y thr v hv l
                        induction l with
                        | nil => intro st h; exact h
                        | cons a l ih =>
                          intro st h
                          rw [List.foldl_cons]
                          apply ih
                          unfold taStep
                          split_ifs with h1 h2
                          · exact h
                          · exact hInvStep _ _ _ h h1 (by have := hμ0 st.ranked a; linarith)
                          · exact h
                      have hInvPass : ∀ y v (st : TAState n), Inv st.ranked v → ∀ l : List (Fin n),
                          (∀ l1 i l2, l = l1 ++ i :: l2 → i ∉ (l1.foldl (taStep (obs y) LL v) st).ranked →
                            ¬ bad y v (l1.foldl (taStep (obs y) LL v) st).ranked
                              (l1.foldl (taStep (obs y) LL v) st).used i) →
                          Inv (l.foldl (taStep (obs y) LL v) st).ranked v ∧
                            ∀ j ∈ l, j ∉ (l.foldl (taStep (obs y) LL v) st).ranked →
                              μ (l.foldl (taStep (obs y) LL v) st).ranked j ≤ v + t := by
                        intro y v st hst l
                        induction l using List.reverseRecOn with
                        | nil => intro _; exact ⟨hst, by simp⟩
                        | append_singleton l a ih =>
                          intro hgood
                          obtain ⟨ih1, ih2⟩ := ih (fun l1 i l2 hl => hgood l1 i (l2 ++ [a]) (by rw [hl]; simp))
                          have hg := hgood l a [] rfl
                          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                          generalize l.foldl (taStep (obs y) LL v) st = st' at ih1 ih2 hg ⊢
                          unfold taStep
                          split_ifs with h1 h2
                          · refine ⟨ih1, ?_⟩
                            intro j hj hj'
                            rw [List.mem_append, List.mem_singleton] at hj
                            rcases hj with hj | rfl
                            · exact ih2 j hj hj'
                            · exact absurd h1 hj'
                          · have hb := hg h1
                            rw [hbad, not_or] at hb
                            have hb1 : v - t ≤ μ st'.ranked a := by
                              by_contra hc
                              exact hb.1 ⟨h2, not_le.1 hc⟩
                            refine ⟨hInvStep _ _ _ ih1 h1 hb1, ?_⟩
                            intro j hj hj'
                            simp only [List.mem_append, List.mem_singleton, not_or] at hj hj'
                            rcases hj with hj | hj
                            · exact (hμmono _ _ _).trans (ih2 j hj hj'.1)
                            · exact absurd hj hj'.2
                          · have hb := hg h1
                            rw [hbad, not_or] at hb
                            refine ⟨ih1, ?_⟩
                            intro j hj hj'
                            simp only [List.mem_append, List.mem_singleton] at hj
                            rcases hj with hj | rfl
                            · exact ih2 j hj hj'
                            · by_contra hc
                              exact hb.2 ⟨not_le.1 h2, not_le.1 hc⟩
                      -- number of passes
                      obtain ⟨K, hK⟩ : ∃ K : ℕ, K = numPasses 1 t α := ⟨_, rfl⟩
                      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = min K n := ⟨_, rfl⟩
                      have hb1 : 1 < 1 + α := by linarith
                      have hinvt : 1 / t = n / eps := by rw [ht, one_div_div]
                      have ht1 : t ≤ 1 := by rw [ht]; exact heps_le
                      have hvM : 1 / (1 + α) ^ M ≤ t := by
                        have h1 : Real.logb (1 + α) (1 / t) ≤ M := by
                          rw [hM, Nat.cast_min, le_min_iff]
                          constructor
                          · rw [hK]; unfold numPasses; push_cast
                            exact (Nat.lt_floor_add_one _).le
                          · rw [hinvt]; exact hpremise
                        rw [Real.logb_le_iff_le_rpow hb1 (by positivity), Real.rpow_natCast] at h1
                        rw [div_le_iff₀ (by positivity)] at h1 ⊢
                        linarith
                      have hvk : ∀ k < M, t ≤ 1 / (1 + α) ^ k := by
                        intro k hk
                        have hkK : k < K := lt_of_lt_of_le hk (by rw [hM]; exact min_le_left _ _)
                        have h0 : 0 ≤ Real.logb (1 + α) (1 / t) := by
                          apply Real.logb_nonneg hb1
                          rw [le_div_iff₀ htpos]; linarith
                        have h1 : (k : ℝ) ≤ Real.logb (1 + α) (1 / t) := by
                          refine le_trans ?_ (Nat.floor_le h0)
                          rw [hK] at hkK
                          unfold numPasses at hkK
                          exact_mod_cast Nat.lt_succ_iff.1 hkK
                        rw [Real.le_logb_iff_rpow_le hb1 (by positivity), Real.rpow_natCast] at h1
                        rw [le_div_iff₀ htpos] at h1
                        rw [le_div_iff₀ (by positivity)]
                        linarith
                      have hall : ∀ i, i ∈ order := fun i => horder.mem_iff.2 (List.mem_finRange i)
                      have hmain : ∀ y : ℕ → ℕ × (Fin n → Bool),
                          (∀ k < M, ∀ j < n, ¬ bad y (1 / (1 + α) ^ k)
                            ((order.take j).foldl (taStep (obs y) LL (1 / (1 + α) ^ k))
                              (taPasses (obs y) LL 1 t α order k)).ranked
                            ((order.take j).foldl (taStep (obs y) LL (1 / (1 + α) ^ k))
                              (taPasses (obs y) LL 1 t α order k)).used (order.getD j i0)) →
                          ∀ pS : List (Fin n), pS.Nodup → pS.length = n →
                            1 / (2 + α) * expHook D τ pS - eps ≤
                              expHook D τ (taPasses (obs y) LL 1 t α order K).ranked := by
                        intro y hgood
                        have hI1 : ∀ k ≤ M, Inv (taPasses (obs y) LL 1 t α order k).ranked (1 / (1 + α) ^ k) := by
                          intro k
                          induction k with
                          | zero =>
                            intro _
                            rw [hInv]
                            refine ⟨by simp [taPasses], by simp [taPasses], ?_⟩
                            intro j _
                            have := hμ1 (taPasses (obs y) LL 1 t α order 0).ranked j
                            rw [pow_zero]
                            linarith
                          | succ k ih =>
                            intro hk
                            have hk' : k < M := hk
                            have ih' := ih hk'.le
                            have hveq : (1 + α) * (1 / (1 + α) ^ (k + 1)) = 1 / (1 + α) ^ k := by
                              rw [pow_succ]; field_simp
                            simp only [taPasses]
                            split_ifs with hc
                            · have hp := hInvPass y (1 / (1 + α) ^ k) _ ih' order (by
                                intro l1 i l2 hl _
                                have hlt : l1.length < n := by
                                  have h := hlen
                                  rw [hl, List.length_append, List.length_cons] at h
                                  omega
                                have := hgood k hk' l1.length hlt
                                have e1 : order.take l1.length = l1 := by rw [hl, List.take_left]
                                have e2 : order.getD l1.length i0 = i := by rw [hl]; simp
                                rw [e1, e2] at this
                                exact this)
                              unfold taPass
                              obtain ⟨hp1, hp2⟩ := hp
                              rw [hInv] at hp1 ⊢
                              refine ⟨hp1.1, hp1.2.1, ?_⟩
                              intro j hj
                              rw [hveq]
                              exact hp2 j (hall j) hj
                            · rw [hInv] at ih' ⊢
                              refine ⟨ih'.1, ih'.2.1, ?_⟩
                              intro j hj
                              exfalso
                              apply hc
                              refine ⟨hvk k hk', ?_⟩
                              have h1 : (j :: (taPasses (obs y) LL 1 t α order k).ranked).Nodup :=
                                List.nodup_cons.2 ⟨hj, ih'.1⟩
                              have h2 := h1.length_le_card
                              rw [Fintype.card_fin, List.length_cons] at h2
                              omega
                        have hI2 : ∀ k, Inv (taPasses (obs y) LL 1 t α order (M + k)).ranked (1 / (1 + α) ^ M) := by
                          intro k
                          induction k with
                          | zero => exact hI1 M le_rfl
                          | succ k ih =>
                            rw [← Nat.add_assoc]
                            simp only [taPasses]
                            split_ifs
                            · unfold taPass
                              exact hInvFree y _ _ hvM _ _ ih
                            · exact ih
                        have hIK := hI2 (K - M)
                        rw [show M + (K - M) = K by have : M ≤ K := (by rw [hM]; exact min_le_left _ _); omega] at hIK
                        generalize (taPasses (obs y) LL 1 t α order K).ranked = pT at hIK ⊢
                        rw [hInv] at hIK
                        obtain ⟨hnd, hA, hB⟩ := hIK
                        intro pS hS hSn
                        have hTn : pT.length ≤ n := by
                          have := hnd.length_le_card
                          rwa [Fintype.card_fin] at this
                        have hc := hcmp pS pT hS hSn hnd
                        have hterm : ∀ r ∈ Finset.range n,
                            (if pS.getD r i0 ∈ pT.take r then 0 else μ (pT.take r) (pS.getD r i0)) ≤
                            (1 + α) * (if r < pT.length then μ (pT.take r) (pT.getD r i0) else 0) + (2 + α) * t := by
                          intro r _
                          have hnn : 0 ≤ (1 + α) * (if r < pT.length then μ (pT.take r) (pT.getD r i0) else 0) := by
                            apply mul_nonneg (by linarith)
                            split_ifs
                            · exact hμ0 _ _
                            · exact le_rfl
                          have hnn2 : 0 ≤ (2 + α) * t := by positivity
                          split_ifs at hnn ⊢ with h1 h2 h2
                          · linarith
                          · linarith
                          · have := hA r h2 _ h1
                            linarith
                          · rw [List.take_of_length_le (not_lt.1 h2)] at h1 ⊢
                            have h3 := hB _ h1
                            have := mul_le_mul_of_nonneg_left hvM (by linarith : (0 : ℝ) ≤ 1 + α)
                            linarith
                        have hs := Finset.sum_le_sum hterm
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                          nsmul_eq_mul, ← Finset.sum_filter] at hs
                        have hfil : (Finset.range n).filter (fun r => r < pT.length) = Finset.range pT.length := by
                          ext r
                          simp only [Finset.mem_filter, Finset.mem_range]
                          omega
                        rw [hfil, ← hHsum pT hnd] at hs
                        have hnt : (n : ℝ) * ((2 + α) * t) = (2 + α) * eps := by
                          rw [ht]; field_simp
                        rw [hnt] at hs
                        have h2 : expHook D τ pS ≤ (2 + α) * (expHook D τ pT + eps) := by linarith
                        have h3 : 1 / (2 + α) * expHook D τ pS ≤ expHook D τ pT + eps := by
                          rw [one_div, inv_mul_le_iff₀ (by linarith)]
                          exact h2
                        linarith
                      have hid : ∀ ω, thresholdAcceptance τ eps delta α order (fun s => Z s ω) =
                          taPasses (obs (fun s => Y s ω)) LL 1 t α order K := by
                        intro ω
                        unfold thresholdAcceptance taOutput
                        rw [hK, hLL, ht]
                        congr 1
                        funext σ i s
                        rw [hobs, hg, hY]
                        by_cases h : firstClick (τ (Z s ω).1) σ i (Z s ω).2
                        · rw [if_pos h, if_pos ((hfcl _ _ _ _).1 h)]
                        · rw [if_neg h, if_neg (fun h' => h ((hfcl _ _ _ _).2 h'))]
                      simp only [hid]
                      obtain ⟨Bk, hBk⟩ : ∃ Bk : ℕ × ℕ → Set Ω, ∀ q, Bk q = {ω | bad (fun s => Y s ω)
                            (1 / (1 + α) ^ q.1)
                            ((order.take q.2).foldl (taStep (obs (fun s => Y s ω)) LL (1 / (1 + α) ^ q.1))
                              (taPasses (obs (fun s => Y s ω)) LL 1 t α order q.1)).ranked
                            ((order.take q.2).foldl (taStep (obs (fun s => Y s ω)) LL (1 / (1 + α) ^ q.1))
                              (taPasses (obs (fun s => Y s ω)) LL 1 t α order q.1)).used (order.getD q.2 i0)} :=
                        ⟨_, fun _ => rfl⟩
                      have hBkP : ∀ q, P (Bk q) ≤ ENNReal.ofReal (delta / n ^ 2) := by
                        intro q
                        rw [hBk]
                        exact hprob (fun y => (order.take q.2).foldl (taStep (obs y) LL (1 / (1 + α) ^ q.1))
                              (taPasses (obs y) LL 1 t α order q.1)) _ _ (hstopfold _ _ _ (hstoppasses q.1))
                      have hBP : P (⋃ q ∈ Finset.range M ×ˢ Finset.range n, Bk q) ≤ ENNReal.ofReal delta := by
                        refine (measure_biUnion_finset_le _ _).trans ?_
                        refine (Finset.sum_le_sum fun q _ => hBkP q).trans ?_
                        rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
                          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                        apply ENNReal.ofReal_le_ofReal
                        have hMn : (M : ℝ) ≤ n := by rw [hM]; exact_mod_cast min_le_right _ _
                        push_cast
                        calc (M : ℝ) * n * (delta / n ^ 2) ≤ n * n * (delta / n ^ 2) := by gcongr
                          _ = delta := by field_simp
                      rw [ENNReal.ofReal_sub _ hdelta.le, ENNReal.ofReal_one, tsub_le_iff_left]
                      refine le_trans ?_ (add_le_add_left hBP _)
                      refine le_trans ?_ (measure_union_le _ _)
                      rw [← measure_univ (μ := P)]
                      apply measure_mono
                      intro ω _
                      by_cases hω : ω ∈ ⋃ q ∈ Finset.range M ×ˢ Finset.range n, Bk q
                      · exact Or.inl hω
                      · right
                        apply hmain
                        intro k hk j hj hb
                        apply hω
                        rw [Set.mem_iUnion₂]
                        refine ⟨(k, j), by simp [hk, hj], ?_⟩
                        rw [hBk]
                        exact hb
