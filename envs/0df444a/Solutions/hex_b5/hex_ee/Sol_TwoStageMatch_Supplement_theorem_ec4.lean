-- Prove2me | solution 1 for TwoStageMatch.Supplement.theorem_ec4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:09:34.706656+00:00
-- url     : https://prove2.me/submissions/c532e2a0-5259-4f34-8569-9dcf8122acc0

import Mathlib
import Definitions.hex_d1.hex_9a.Def_TwoStageMatch_Supplement_Algorithm3

open TwoStageMatch
open TwoStageMatch.Supplement

/-- **Theorem EC.4** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.ec20; proof pp.ec20–ec21).
In single-stage joint matching and pricing for demand efficiency, Algorithm 3 is
`(1 − 1/e)`-competitive.

Stated against the ex ante relaxation `𝒫^EAR` (the benchmark of §5, p.25, and of §EC.7): on every
single-stage instance (`D₁ = ∅`, all supply weights `0`) whose value laws are atomless with finite
mean, every run of Algorithm 3 has expected demand efficiency at least `(1 − 1/e)` times the
optimal value of `𝒫^EAR`.

**Formalization Note.** `D₁ = ∅` is `IsEmpty D₁`. The optimal value of `𝒫^EAR` is the objective of
the run's own optimal solution `x`. By Lemma 4 the bound also holds against `OPT_offline-MP`. -/
theorem solution {D₁ D₂ S : Type*} [Fintype D₁] [Fintype D₂] [Fintype S] [DecidableEq D₁]
    [DecidableEq D₂] [DecidableEq S] (I : MPInstance D₁ D₂ S) (hI : I.Regular)
    (hD₁ : IsEmpty D₁) (hw : ∀ j, I.w j = 0) (r : Run3 I) :
    (1 - 1 / Real.exp 1) * earObjective I r.x ≤ r.demandEfficiency := by
      open MeasureTheory in
      focus
        have L_exp : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → (1 - 1 / Real.exp 1) * σ ≤ 1 - Real.exp (-σ) := by
          intro σ h0 h1
          have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ)) (by linarith : (0:ℝ) ≤ 1 - σ) h0 (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
          have : σ * -1 = -σ := by ring
          rw [this] at hc
          rw [one_div, ← Real.exp_neg]
          nlinarith
        have L_D : ∀ (U : Finset D₂) (s : D₂ → ℝ), (∀ i, 0 ≤ s i) → ∑ i ∈ U, s i ≤ 1 →
            (1 - 1 / Real.exp 1) * ∑ i ∈ U, s i ≤ 1 - ∏ i ∈ U, (1 - s i) := by
          intro U s hs0 hs1
          have hp : ∏ i ∈ U, (1 - s i) ≤ ∏ i ∈ U, Real.exp (- s i) := by
            apply Finset.prod_le_prod
            · intro i hi
              have : s i ≤ ∑ j ∈ U, s j := Finset.single_le_sum (fun j _ => hs0 j) hi
              linarith
            · intro i _
              have := Real.add_one_le_exp (- s i); linarith
          rw [← Real.exp_sum, Finset.sum_neg_distrib] at hp
          have := L_exp (∑ i ∈ U, s i) (Finset.sum_nonneg (fun i _ => hs0 i)) hs1
          linarith
        have L_thr : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Set.Iio 0) = 0 → ∀ y : ℝ, y ≤ 1 →
            y ≤ (μ (Set.Ici (threshold μ y))).toReal := by
          intro μ hμ hneg y hy1
          have hIci0 : (μ (Set.Ici 0)).toReal = 1 := by
            rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hneg]; simp
          unfold threshold
          set A := {t : ℝ | y ≤ (μ (Set.Ioi t)).toReal} with hA
          by_cases hne : A.Nonempty
          · by_cases hbdd : BddAbove A
            · set T := sSup A
              have key : ∀ t < T, ENNReal.ofReal y ≤ μ (Set.Ioi t) := by
                intro t ht
                obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne ht
                have h1 : y ≤ (μ (Set.Ioi s)).toReal := hs
                have h2 : μ (Set.Ioi s) ≤ μ (Set.Ioi t) := measure_mono (Set.Ioi_subset_Ioi hts.le)
                calc ENNReal.ofReal y ≤ ENNReal.ofReal (μ (Set.Ioi s)).toReal := ENNReal.ofReal_le_ofReal h1
                  _ = μ (Set.Ioi s) := ENNReal.ofReal_toReal (measure_ne_top _ _)
                  _ ≤ _ := h2
              let s : ℕ → Set ℝ := fun n => Set.Ioi (T - 1 / ((n:ℝ) + 1))
              have hanti : Antitone s := by
                intro m n hmn
                apply Set.Ioi_subset_Ioi
                have : (1:ℝ) / ((n:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) := by
                  apply one_div_le_one_div_of_le (by positivity)
                  exact_mod_cast Nat.add_le_add_right hmn 1
                linarith
              have hinter : (⋂ n, s n) = Set.Ici T := by
                ext t
                simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_Ici, s]
                constructor
                · intro h
                  by_contra hlt
                  rw [not_le] at hlt
                  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
                  have := h n
                  linarith
                · intro h n
                  have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                  linarith
              have hmeas := hanti.measure_iInter (μ := μ) (fun n => measurableSet_Ioi.nullMeasurableSet)
                ⟨0, measure_ne_top _ _⟩
              rw [hinter] at hmeas
              have : ENNReal.ofReal y ≤ μ (Set.Ici T) := by
                rw [hmeas]
                apply le_iInf
                intro n
                apply key
                have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                show T - 1 / ((n:ℝ) + 1) < T
                linarith
              exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 this
            · rw [Real.sSup_of_not_bddAbove hbdd, hIci0]; exact hy1
          · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty, hIci0]; exact hy1
        have Core : ∀ (ρ : D₂ → Option S → ℝ), (∀ i, ∑ o, ρ i o = 1) →
            ∀ (ev : D₂ → Option S → Prop) [∀ i o, Decidable (ev i o)] (s c : D₂ → ℝ),
            (∀ i, ∑ o, (if ev i o then ρ i o else 0) = s i) → (∀ i, 0 ≤ s i) → ∑ i, s i ≤ 1 →
            (∀ i, 0 ≤ c i) →
            (1 - 1 / Real.exp 1) * ∑ i, s i * c i ≤
              ∑ π : D₂ → Option S, (∏ i, ρ i (π i)) *
                (((Finset.univ.filter (fun i => ev i (π i))).sup (fun i => (c i).toNNReal) : NNReal) : ℝ) := by
          intro ρ hρ ev _ s c hs hs0 hs1 hc
          set κ := 1 - 1 / Real.exp 1
          let g : Finset D₂ → ℝ := fun U => ∑ π : D₂ → (Option S), (∏ i, ρ i (π i)) *
                (((U.filter (fun i => ev i (π i))).sup (fun i => (c i).toNNReal) : NNReal) : ℝ)
          have hprod : ∀ h : D₂ → (Option S) → ℝ, ∑ π : D₂ → (Option S), (∏ i, ρ i (π i)) * ∏ i, h i (π i) =
              ∏ i, ∑ o, ρ i o * h i o := by
            intro h
            rw [Fintype.prod_sum]
            simp [Finset.prod_mul_distrib]
          have step : ∀ a U, a ∉ U → (∀ x ∈ U, c a ≤ c x) →
              g (insert a U) = g U + c a * (s a * ∏ i ∈ U, (1 - s i)) := by
            intro a U haU hmin
            let h : D₂ → (Option S) → ℝ := fun i o => if i = a then (if ev a o then 1 else 0)
              else if i ∈ U then (if ev i o then 0 else 1) else 1
            have hpt : ∀ π : D₂ → (Option S),
                (((((insert a U).filter (fun i => ev i (π i))).sup (fun i => (c i).toNNReal) : NNReal) : ℝ))
                = (((U.filter (fun i => ev i (π i))).sup (fun i => (c i).toNNReal) : NNReal) : ℝ)
                  + c a * ∏ i, h i (π i) := by
              intro π
              have hP : ∏ i, h i (π i) = if ev a (π a) ∧ ∀ i ∈ U, ¬ ev i (π i) then 1 else 0 := by
                split_ifs with hcond
                · apply Finset.prod_eq_one
                  intro i _
                  simp only [h]
                  by_cases h1 : i = a
                  · subst h1; simp [hcond.1]
                  · by_cases h2 : i ∈ U
                    · simp [h1, h2, hcond.2 i h2]
                    · simp [h1, h2]
                · rw [not_and_or] at hcond
                  rcases hcond with hc1 | hc2
                  · apply Finset.prod_eq_zero (Finset.mem_univ a)
                    simp [h, hc1]
                  · push_neg at hc2
                    obtain ⟨i, hiU, hev⟩ := hc2
                    apply Finset.prod_eq_zero (Finset.mem_univ i)
                    have hia : i ≠ a := fun e => haU (e ▸ hiU)
                    simp [h, hia, hiU, hev]
              rw [hP, Finset.filter_insert]
              by_cases hea : ev a (π a)
              · rw [if_pos hea, Finset.sup_insert]
                by_cases hemp : ∀ i ∈ U, ¬ ev i (π i)
                · have : U.filter (fun i => ev i (π i)) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]; exact hemp
                  rw [this, if_pos ⟨hea, hemp⟩]; simp [hc a]
                · rw [if_neg (by tauto)]
                  push_neg at hemp
                  obtain ⟨i, hiU, hev⟩ := hemp
                  have hmem : i ∈ U.filter (fun i => ev i (π i)) := Finset.mem_filter.2 ⟨hiU, hev⟩
                  have hle : (c a).toNNReal ≤ (U.filter (fun i => ev i (π i))).sup (fun i => (c i).toNNReal) :=
                    le_trans (Real.toNNReal_le_toNNReal (hmin i hiU)) (Finset.le_sup (f := fun i => (c i).toNNReal) hmem)
                  rw [sup_eq_right.2 hle]; simp
              · rw [if_neg hea, if_neg (by tauto)]; simp
            have hsum : ∑ π : D₂ → (Option S), (∏ i, ρ i (π i)) * ∏ i, h i (π i) = s a * ∏ i ∈ U, (1 - s i) := by
              rw [hprod]
              have hfac : ∀ i, ∑ o, ρ i o * h i o = if i = a then s a else if i ∈ U then 1 - s i else 1 := by
                intro i
                by_cases hia : i = a
                · subst hia; simp only [h, if_true, ← hs]
                  apply Finset.sum_congr rfl; intro o _; split_ifs <;> simp
                · by_cases hiU : i ∈ U
                  · have e1 : ∀ o, ρ i o * (if ev i o then 0 else 1) = ρ i o - (if ev i o then ρ i o else 0) := by
                      intro o; split_ifs <;> ring
                    simp only [h, hia, hiU, if_true, if_false]
                    rw [Finset.sum_congr rfl (fun o _ => e1 o), Finset.sum_sub_distrib, hρ, hs]
                  · simp [h, hia, hiU, hρ i]
              simp_rw [hfac]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), if_pos rfl]
              congr 1
              have hsub : U ⊆ Finset.univ.erase a := fun i hi =>
                Finset.mem_erase.2 ⟨fun e => haU (e ▸ hi), Finset.mem_univ i⟩
              rw [← Finset.prod_subset hsub (fun i hi hiU => by
                have : i ≠ a := (Finset.mem_erase.1 hi).1
                simp [this, hiU])]
              apply Finset.prod_congr rfl
              intro i hi
              have : i ≠ a := fun e => haU (e ▸ hi)
              simp [this, hi]
            show ∑ π : D₂ → (Option S), _ = (∑ π : D₂ → (Option S), _) + _
            simp_rw [hpt, mul_add, Finset.sum_add_distrib]
            rw [← hsum, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro π _; ring
          have main : ∀ U : Finset D₂, ∀ m, 0 ≤ m → (∀ i ∈ U, m ≤ c i) →
              m * (1 - ∏ i ∈ U, (1 - s i) - κ * ∑ i ∈ U, s i) ≤ g U - κ * ∑ i ∈ U, s i * c i := by
            intro U
            induction U using Finset.induction_on_min_value c with
            | empty =>
              intro m _ _
              simp [g]
            | insert a U haU hmin ih =>
              intro m hm hmU
              have hca : m ≤ c a := hmU a (Finset.mem_insert_self a U)
              have ih' := ih (c a) (hc a) hmin
              rw [step a U haU hmin, Finset.prod_insert haU, Finset.sum_insert haU, Finset.sum_insert haU]
              have hD : 0 ≤ 1 - (1 - s a) * ∏ i ∈ U, (1 - s i) - κ * (s a + ∑ i ∈ U, s i) := by
                have := L_D (insert a U) s hs0 (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ _) (fun i _ _ => hs0 i)) hs1)
                rw [Finset.prod_insert haU, Finset.sum_insert haU] at this
                linarith
              nlinarith [mul_le_mul_of_nonneg_right hca hD]
          have := main Finset.univ 0 le_rfl (fun i _ => hc i)
          simp only [zero_mul] at this
          show κ * _ ≤ g Finset.univ
          linarith
        have C1 : ∀ (q : D₂ → ℝ), (∀ i, 0 ≤ q i) → (∀ i, q i ≤ 1) →
            ∀ (z : D₂ → Option S → ℝ), (∀ i o, 0 ≤ z i o) → (∀ i, ∑ o, z i o = 1) →
            ∀ (o₀ : Option S) (F : Finset D₂ → ℝ) (B : (D₂ → Option S) → ℝ),
            (∀ T π, (∀ i, i ∉ T → π i = o₀) → B π ≤ F T) →
            ∑ π : D₂ → Option S, (∏ i, (q i * z i (π i) + (1 - q i) * (if π i = o₀ then 1 else 0))) * B π ≤
              ∑ T : Finset D₂, ((∏ i ∈ T, q i) * ∏ i ∈ Tᶜ, (1 - q i)) * F T := by
          intro q hq0 hq1 z hz0 hz1 o₀ F B hFB
          let κ : Finset D₂ → (D₂ → (Option S)) → ℝ := fun T π =>
            ∏ i, (if i ∈ T then z i (π i) else if π i = o₀ then 1 else 0)
          have hκsum : ∀ T, ∑ π : D₂ → (Option S), κ T π = 1 := by
            intro T
            simp only [κ]
            rw [← Fintype.prod_sum (fun i o => if i ∈ T then z i o else if o = o₀ then (1:ℝ) else 0)]
            apply Finset.prod_eq_one
            intro i _
            by_cases hi : i ∈ T
            · simp [hi, hz1]
            · simp [hi]
          have hκ0 : ∀ T π, 0 ≤ κ T π := by
            intro T π
            apply Finset.prod_nonneg
            intro i _
            split_ifs <;> simp [hz0]
          have hle : ∀ T, ∑ π : D₂ → (Option S), κ T π * B π ≤ F T := by
            intro T
            calc ∑ π : D₂ → (Option S), κ T π * B π ≤ ∑ π : D₂ → (Option S), κ T π * F T := by
                  apply Finset.sum_le_sum
                  intro π _
                  by_cases h0 : κ T π = 0
                  · simp [h0]
                  · apply mul_le_mul_of_nonneg_left _ (hκ0 T π)
                    apply hFB
                    intro i hi
                    by_contra hne
                    apply h0
                    apply Finset.prod_eq_zero (Finset.mem_univ i)
                    simp [hi, hne]
              _ = F T := by rw [← Finset.sum_mul, hκsum, one_mul]
          have hexp : ∀ π : D₂ → (Option S), ∏ i, (q i * z i (π i) + (1 - q i) * (if π i = o₀ then 1 else 0)) =
              ∑ T : Finset D₂, ((∏ i ∈ T, q i) * ∏ i ∈ Tᶜ, (1 - q i)) * κ T π := by
            intro π
            rw [Fintype.prod_add]
            apply Finset.sum_congr rfl
            intro T _
            have : κ T π = (∏ i ∈ T, z i (π i)) * ∏ i ∈ Tᶜ, (if π i = o₀ then (1:ℝ) else 0) := by
              simp only [κ]
              rw [Finset.prod_ite]
              congr 1
              · apply Finset.prod_congr (by ext; simp) (fun _ _ => rfl)
              · apply Finset.prod_congr (by ext; simp) (fun _ _ => rfl)
            rw [this, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            ring
          calc ∑ π : D₂ → (Option S), (∏ i, (q i * z i (π i) + (1 - q i) * (if π i = o₀ then 1 else 0))) * B π
              = ∑ T : Finset D₂, ((∏ i ∈ T, q i) * ∏ i ∈ Tᶜ, (1 - q i)) * ∑ π : D₂ → (Option S), κ T π * B π := by
                simp_rw [hexp, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro T _; apply Finset.sum_congr rfl; intro π _; ring
            _ ≤ _ := by
                apply Finset.sum_le_sum
                intro T _
                apply mul_le_mul_of_nonneg_left (hle T)
                apply mul_nonneg
                · exact Finset.prod_nonneg (fun i _ => hq0 i)
                · exact Finset.prod_nonneg (fun i _ => by linarith [hq1 i])
        have P2 : ∀ (μ : D₂ → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) →
            (∀ i, Integrable (fun v : ℝ => v) (μ i)) → ∀ (p : D₂ → ℝ)
            (K : Finset D₂ → Finset ((D₁ ⊕ D₂) × S)) (idx : (D₁ ⊕ D₂) × S → D₂),
            (∀ T, ∀ e ∈ K T, idx e ∈ T) →
            ∫ v, ∑ e ∈ K (acceptSet p v), v (idx e) ∂(Measure.pi μ) =
              ∑ T : Finset D₂, ((∏ i ∈ T, (μ i (Set.Ici (p i))).toReal) *
                ∏ i ∈ Tᶜ, (1 - (μ i (Set.Ici (p i))).toReal)) *
                ∑ e ∈ K T, condMean (μ (idx e)) (p (idx e)) := by
          intro μ hμ hint p K idx hK
          classical
          let Sk : Finset D₂ → D₂ → Set ℝ := fun T k => if k ∈ T then Set.Ici (p k) else Set.Iio (p k)
          have hSk : ∀ T k, MeasurableSet (Sk T k) := by
            intro T k; simp only [Sk]; split_ifs
            · exact measurableSet_Ici
            · exact measurableSet_Iio
          let f : Finset D₂ → ((D₁ ⊕ D₂) × S) → D₂ → ℝ → ℝ := fun T e k t =>
            (if t ∈ Sk T k then (1:ℝ) else 0) * (if k = idx e then t else 1)
          have hind : ∀ (S : Set ℝ) (g : ℝ → ℝ), (fun t => (if t ∈ S then (1:ℝ) else 0) * g t) = S.indicator g := by
            intro S g; funext t; simp [Set.indicator_apply]
          have hpt : ∀ v : D₂ → ℝ, ∑ e ∈ K (acceptSet p v), v (idx e) =
              ∑ T : Finset D₂, ∑ e ∈ K T, ∏ k, f T e k (v k) := by
            intro v
            have hA : ∀ T, (∀ k, v k ∈ Sk T k) ↔ acceptSet p v = T := by
              intro T
              constructor
              · intro h
                ext k
                have := h k
                simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hk : k ∈ T
                · simp only [Sk, hk, if_true, Set.mem_Ici] at this; simp [hk, this]
                · simp only [Sk, hk, if_false, Set.mem_Iio] at this; simp [hk, not_le.2 this]
              · rintro rfl k
                by_cases hk : p k ≤ v k
                · have : k ∈ acceptSet p v := by simp [acceptSet, hk]
                  simp [Sk, this, hk]
                · have : k ∉ acceptSet p v := by simp [acceptSet, hk]
                  simp [Sk, this, not_le.1 hk]
            have h1 : ∀ T e, ∏ k, f T e k (v k) = (if acceptSet p v = T then 1 else 0) * v (idx e) := by
              intro T e
              simp only [f]
              rw [Finset.prod_mul_distrib, Fintype.prod_boole, Fintype.prod_ite_eq']
              simp only [hA]
            simp_rw [h1, ← Finset.mul_sum]
            rw [Finset.sum_eq_single (acceptSet p v)]
            · simp
            · intro T _ hT; simp [Ne.symm hT]
            · simp
          have hfint : ∀ T e k, Integrable (f T e k) (μ k) := by
            intro T e k
            show Integrable (fun t => (if t ∈ Sk T k then (1:ℝ) else 0) * (if k = idx e then t else 1)) (μ k)
            rw [hind]
            apply Integrable.indicator _ (hSk T k)
            by_cases hk : k = idx e
            · simp only [hk, if_true]; exact hint _
            · simp only [hk, if_false]; exact integrable_const _
          have hfac : ∀ T e, idx e ∈ T → ∀ k, ∫ t, f T e k t ∂(μ k) =
              (if k = idx e then condMean (μ (idx e)) (p (idx e)) else 1) *
                (if k ∈ T then (μ k (Set.Ici (p k))).toReal else 1 - (μ k (Set.Ici (p k))).toReal) := by
            intro T e he k
            show ∫ t, (fun t => (if t ∈ Sk T k then (1:ℝ) else 0) * (if k = idx e then t else 1)) t ∂(μ k) = _
            rw [hind, integral_indicator (hSk T k)]
            by_cases hk : k = idx e
            · subst hk
              simp only [Sk, he, if_true]
              unfold condMean
              by_cases hq : (μ (idx e) (Set.Ici (p (idx e)))).toReal = 0
              · have h0 : μ (idx e) (Set.Ici (p (idx e))) = 0 := by
                  rcases (ENNReal.toReal_eq_zero_iff _).1 hq with h | h
                  · exact h
                  · exact absurd h (measure_ne_top _ _)
                rw [hq, mul_zero]
                exact setIntegral_measure_zero _ h0
              · rw [div_mul_cancel₀ _ hq]
            · simp only [hk, if_false, one_mul]
              by_cases hkT : k ∈ T
              · simp only [Sk, hkT, if_true]
                rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
              · simp only [Sk, hkT, if_false]
                rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, ← Set.compl_Ici,
                  prob_compl_eq_one_sub measurableSet_Ici, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
                simp
          rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
          rw [integral_finset_sum _ (fun T _ => integrable_finset_sum _ (fun e _ => Integrable.fintype_prod (hfint T e)))]
          apply Finset.sum_congr rfl
          intro T _
          rw [integral_finset_sum _ (fun e _ => Integrable.fintype_prod (hfint T e)), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          rw [integral_fintype_prod_eq_prod]
          rw [Finset.prod_congr rfl (fun k _ => hfac T e (hK T e he) k), Finset.prod_mul_distrib,
            Fintype.prod_ite_eq', Finset.prod_ite]
          have e1 : Finset.univ.filter (fun k => k ∈ T) = T := by ext; simp
          have e2 : Finset.univ.filter (fun k => ¬ k ∈ T) = Tᶜ := by ext; simp
          rw [e1, e2]
          ring
        classical
        have := hD₁
        obtain ⟨hx0, hxE, hxrow, hxcol⟩ := r.x_opt.1
        set x : D₂ → S → ℝ := fun i j => r.x (Sum.inr i) j with hxdef
        set y : D₂ → ℝ := fun i => ∑ j, x i j with hydef
        set c : D₂ → ℝ := fun i => condMean (I.F i) (r.p i) with hcdef
        set q : D₂ → ℝ := fun i => ((I.F i : Measure ℝ) (Set.Ici (r.p i))).toReal with hqdef
        have hc0 : ∀ i, 0 ≤ c i := by
          intro i
          apply div_nonneg _ ENNReal.toReal_nonneg
          apply setIntegral_nonneg_of_ae_restrict
          apply ae_restrict_of_ae
          have : ∀ᵐ v ∂(I.F i : Measure ℝ), v ∉ Set.Iio 0 := measure_eq_zero_iff_ae_notMem.1 (I.F_nonneg i)
          filter_upwards [this] with v hv
          simpa using hv
        have hy0 : ∀ i, 0 ≤ y i := fun i => Finset.sum_nonneg (fun j _ => hx0 _ _)
        have hy1 : ∀ i, y i ≤ 1 := fun i => hxrow (Sum.inr i)
        have hq0 : ∀ i, 0 ≤ q i := fun i => ENNReal.toReal_nonneg
        have hq1 : ∀ i, q i ≤ 1 := by
          intro i
          have : (I.F i : Measure ℝ) (Set.Ici (r.p i)) ≤ 1 := prob_le_one
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
        have hyq : ∀ i, y i ≤ q i := by
          intro i
          rcases (hy0 i).lt_or_eq with hpos | hzero
          · have hp := r.p_eq i hpos
            show y i ≤ ((I.F i : Measure ℝ) (Set.Ici (r.p i))).toReal
            rw [hp]
            exact L_thr _ inferInstance (I.F_nonneg i) _ (hy1 i)
          · rw [← hzero]; exact hq0 i
        have hxle : ∀ i j, x i j ≤ y i := fun i j =>
          Finset.single_le_sum (f := fun j => x i j) (fun j _ => hx0 _ _) (Finset.mem_univ j)
        have hcol : ∀ j, ∑ i, x i j ≤ 1 := by
          intro j
          have := hxcol j
          rw [Fintype.sum_sum_type] at this
          simpa using this
        -- demand efficiency as a finite sum
        have hnil : r.order = [] := List.eq_nil_iff_forall_not_mem.2 (fun a => (hD₁.false a).elim)
        have hDE : r.demandEfficiency =
            ∫ v, ∑ e ∈ r.M₂ ∅ (acceptSet r.p v), Sum.elim (fun _ => 0) v e.1 ∂(valueLaw I) := by
          unfold Run3.demandEfficiency firstStageLaw
          rw [hnil]
          simp [simDist]
        let idx : (D₁ ⊕ D₂) × S → D₂ := fun e => Sum.elim (fun a => (hD₁.false a).elim) id e.1
        have hElim : ∀ (e : (D₁ ⊕ D₂) × S) (v : D₂ → ℝ), Sum.elim (fun _ => (0:ℝ)) v e.1 = v (idx e) := by
          rintro ⟨d, j⟩ v
          cases d with
          | inl a => exact (hD₁.false a).elim
          | inr i => rfl
        have hK : ∀ T, ∀ e ∈ r.M₂ ∅ T, idx e ∈ T := by
          intro T e he
          have h := ((r.M₂_matching ∅ T).1 e he).2.1
          simp only [secondStage, Finset.mem_image] at h
          obtain ⟨i, hi, hie⟩ := h
          rcases e with ⟨d, j⟩
          simp only at hie
          subst hie
          exact hi
        let F : Finset D₂ → ℝ := fun T => ∑ e ∈ r.M₂ ∅ T, c (idx e)
        have hDE2 : r.demandEfficiency = ∑ T : Finset D₂, ((∏ i ∈ T, q i) * ∏ i ∈ Tᶜ, (1 - q i)) * F T := by
          rw [hDE]
          simp_rw [hElim]
          exact P2 (fun i => (I.F i : Measure ℝ)) (fun i => inferInstance) (fun i => (hI i).2) r.p (r.M₂ ∅) idx hK

        -- the proposal scheme
        let cc : D₂ → NNReal := fun i => (c i).toNNReal
        let Pr : (D₂ → Option S) → S → Finset D₂ := fun π j =>
          Finset.univ.filter (fun i => π i = some j ∧ 0 < x i j)
        let B : (D₂ → Option S) → ℝ := fun π => ∑ j, (((Pr π j).sup cc : NNReal) : ℝ)
        have hpick : ∀ π j, ∃ o : Option D₂, (∀ i, o = some i → (π i = some j ∧ 0 < x i j) ∧
            (((Pr π j).sup cc : NNReal) : ℝ) = c i) ∧ (o = none → Pr π j = ∅) := by
          intro π j
          by_cases h : (Pr π j).Nonempty
          · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ h cc
            refine ⟨some i, ?_, by simp⟩
            intro i' hi'
            cases hi'
            refine ⟨by simpa [Pr] using hi, ?_⟩
            rw [heq]; exact Real.coe_toNNReal _ (hc0 i)
          · exact ⟨none, by simp, fun _ => Finset.not_nonempty_iff_eq_empty.1 h⟩
        choose pick hpick using hpick
        let Mset : (D₂ → Option S) → Finset ((D₁ ⊕ D₂) × S) := fun π =>
          Finset.univ.filter (fun e => ∃ i, e.1 = Sum.inr i ∧ pick π e.2 = some i)
        have hFB : ∀ T π, (∀ i, i ∉ T → π i = none) → B π ≤ F T := by
          intro T π hT
          have hmatch : IsMatching I.E (secondStage T) (Finset.univ \ matchedSupply (∅ : Finset ((D₁ ⊕ D₂) × S))) (Mset π) := by
            refine ⟨?_, ?_, ?_⟩
            · rintro ⟨d, j⟩ he
              simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at he
              obtain ⟨i, rfl, hi⟩ := he
              obtain ⟨⟨hπ, hxp⟩, _⟩ := (hpick π j).1 i hi
              refine ⟨(hxE _ _ (ne_of_gt hxp)).1, ?_, by simp [matchedSupply]⟩
              simp only [secondStage, Finset.mem_image]
              refine ⟨i, ?_, rfl⟩
              by_contra hiT
              rw [hT i hiT] at hπ
              exact absurd hπ (by simp)
            · rintro ⟨d, j⟩ he ⟨d', j'⟩ he' hdd
              simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
              obtain ⟨i, rfl, hi⟩ := he
              obtain ⟨i', rfl, hi'⟩ := he'
              simp only at hdd
              have := Sum.inr_injective hdd
              subst this
              have h1 := ((hpick π j).1 i hi).1.1
              have h2 := ((hpick π j').1 i hi').1.1
              rw [h1] at h2
              cases h2
              rfl
            · rintro ⟨d, j⟩ he ⟨d', j'⟩ he' hjj
              simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
              obtain ⟨i, rfl, hi⟩ := he
              obtain ⟨i', rfl, hi'⟩ := he'
              simp only at hjj
              subst hjj
              rw [hi] at hi'
              cases hi'
              rfl
          have hmax := r.M₂_max ∅ T (Mset π) hmatch
          have hFv : F T = vwWeight (secondStageWeight I r.p) I.w (r.M₂ ∅ T) := by
            unfold vwWeight
            apply Finset.sum_congr rfl
            rintro ⟨d, j⟩ _
            cases d with
            | inl a => exact (hD₁.false a).elim
            | inr i => simp [hw, secondStageWeight, idx, c]
          have hBv : vwWeight (secondStageWeight I r.p) I.w (Mset π) = B π := by
            unfold vwWeight
            simp only [Mset, hw, add_zero]
            rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
            simp only [B]
            apply Finset.sum_congr rfl
            intro j _
            rw [Fintype.sum_sum_type]
            simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
            have hs : ∀ i : D₂, (if ∃ i', (Sum.inr i : D₁ ⊕ D₂) = Sum.inr i' ∧ pick π j = some i' then
                secondStageWeight I r.p (Sum.inr i) else 0) = if pick π j = some i then c i else 0 := by
              intro i
              simp [secondStageWeight, c]
            simp_rw [hs]
            rcases hpj : pick π j with _ | i0
            · simp [(hpick π j).2 hpj]
            · rw [((hpick π j).1 i0 hpj).2]
              simp
          rw [hFv, ← hBv]
          exact hmax

        let z : D₂ → Option S → ℝ := fun i o => if q i = 0 then (if o = none then 1 else 0)
            else Option.elim o (1 - y i / q i) (fun j => x i j / q i)
        have hz0 : ∀ i o, 0 ≤ z i o := by
          intro i o
          by_cases hq : q i = 0
          · simp only [z, hq, if_true]; split_ifs <;> norm_num
          · have hqpos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hq)
            simp only [z, hq, if_false]
            cases o with
            | none =>
              show 0 ≤ 1 - y i / q i
              have : y i / q i ≤ 1 := (div_le_one hqpos).2 (hyq i)
              linarith
            | some j => show 0 ≤ x i j / q i; exact div_nonneg (hx0 _ _) hqpos.le
        have hz1 : ∀ i, ∑ o, z i o = 1 := by
          intro i
          by_cases hq : q i = 0
          · rw [Fintype.sum_option]; simp only [z, hq, if_true]; simp
          · simp only [z, hq, if_false]
            rw [Fintype.sum_option]
            show (1 - y i / q i) + ∑ j, x i j / q i = 1
            rw [← Finset.sum_div]
            show 1 - y i / q i + y i / q i = 1
            ring
        let ρ : D₂ → Option S → ℝ := fun i o => Option.elim o (1 - y i) (fun j => x i j)
        have hρz : ∀ i o, q i * z i o + (1 - q i) * (if o = none then 1 else 0) = ρ i o := by
          intro i o
          by_cases hq : q i = 0
          · have hy : y i = 0 := le_antisymm (hq ▸ hyq i) (hy0 i)
            cases o with
            | none => simp [z, ρ, hq, hy]
            | some j =>
              have : x i j = 0 := le_antisymm (hy ▸ hxle i j) (hx0 _ _)
              simp [z, ρ, hq, this]
          · cases o with
            | none => simp only [z, ρ, hq, if_false, Option.elim, if_true]; field_simp; ring
            | some j => simp only [z, ρ, hq, if_false, Option.elim]; field_simp; simp
        have hC1 := C1 q hq0 hq1 z hz0 hz1 none F B hFB
        simp_rw [hρz] at hC1
        have hcore : ∀ j, (1 - 1 / Real.exp 1) * ∑ i, x i j * c i ≤
            ∑ π : D₂ → Option S, (∏ i, ρ i (π i)) * (((Pr π j).sup cc : NNReal) : ℝ) := by
          intro j
          have hρ1 : ∀ i, ∑ o, ρ i o = 1 := by
            intro i; rw [Fintype.sum_option]; show 1 - y i + y i = 1; ring
          have hs : ∀ i, ∑ o, (if o = some j ∧ 0 < x i j then ρ i o else 0) = x i j := by
            intro i
            rw [Fintype.sum_option]
            by_cases hx : 0 < x i j
            · simp [ρ, hx]
            · have : x i j = 0 := le_antisymm (not_lt.1 hx) (hx0 _ _)
              simp [ρ, this]
          exact Core ρ hρ1 (fun i o => o = some j ∧ 0 < x i j) (fun i => x i j) c hs
            (fun i => hx0 _ _) (hcol j) hc0
        have hB : ∑ π : D₂ → Option S, (∏ i, ρ i (π i)) * B π =
            ∑ j, ∑ π : D₂ → Option S, (∏ i, ρ i (π i)) * (((Pr π j).sup cc : NNReal) : ℝ) := by
          simp only [B, Finset.mul_sum]; rw [Finset.sum_comm]
        have hear : earObjective I r.x = ∑ j, ∑ i, x i j * c i := by
          unfold earObjective
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hw, zero_mul,
            Finset.sum_const_zero, add_zero]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rcases (hy0 i).lt_or_eq with hpos | hzero
          · rw [← r.p_eq i hpos]
            show c i * y i = ∑ j, x i j * c i
            rw [← Finset.sum_mul]; ring
          · have h0 : demandLoad r.x (Sum.inr i) = 0 := hzero.symm
            rw [h0, mul_zero, ← Finset.sum_mul]
            show 0 = y i * c i
            rw [← hzero]; ring
        rw [hear, hDE2]
        calc (1 - 1 / Real.exp 1) * ∑ j, ∑ i, x i j * c i
            = ∑ j, (1 - 1 / Real.exp 1) * ∑ i, x i j * c i := Finset.mul_sum _ _ _
          _ ≤ ∑ j, ∑ π : D₂ → Option S, (∏ i, ρ i (π i)) * (((Pr π j).sup cc : NNReal) : ℝ) :=
              Finset.sum_le_sum (fun j _ => hcore j)
          _ = ∑ π : D₂ → Option S, (∏ i, ρ i (π i)) * B π := hB.symm
          _ ≤ _ := hC1
