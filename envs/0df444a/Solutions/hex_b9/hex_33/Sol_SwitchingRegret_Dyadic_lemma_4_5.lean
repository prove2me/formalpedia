-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:58.96328+00:00
-- url     : https://prove2.me/submissions/cee7c068-ff5b-4270-86c5-df1ef0ccb155

import Theorems.hex_d2.hex_14.Thm_SwitchingRegret_Dyadic_lemma_A_2
import Theorems.hex_37.hex_71.Thm_SwitchingRegret_Dyadic_epochLaw_le_of_assemble
import Theorems.hex_30.hex_03.Thm_SwitchingRegret_Dyadic_cont_path_eq
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts
import Theorems.hex_2f.hex_11.Thm_SwitchingRegret_Dyadic_dyadic_counts

open MeasureTheory

namespace SwitchingRegret.Dyadic.L45

open SwitchingRegret.Dyadic

open Classical in
/-- The cover is a pairwise disjoint family. -/
theorem L45_cover_admissible {K T : ℕ} (hT1 : 1 ≤ T) (u : ℕ → Fin K) (tau n : ℕ)
    (family : Finset (Dyad T)) (hfam : family ⊆ cover T tau n u) :
    admissibleFamily tau u family := by
  have hmem : ∀ J ∈ family, J ∈ future T tau ∧ (last J ≤ n ∧ constantOn u J) ∧
      ∀ J' ∈ (future T tau).filter (fun J => last J ≤ n ∧ constantOn u J),
        rounds J ⊆ rounds J' → rounds J' ⊆ rounds J := by
    intro J hJ
    have := hfam hJ
    simp only [cover, Finset.mem_filter] at this
    exact ⟨this.1.1, this.1.2, fun J' hJ' => this.2 J' (Finset.mem_filter.1 hJ')⟩
  have hdy : ∀ J ∈ family, J ∈ dyadics T := by
    intro J hJ
    have := (hmem J hJ).1
    simp only [future, Finset.mem_filter] at this
    exact this.1
  have hcand : ∀ J ∈ family, J ∈ (future T tau).filter (fun J => last J ≤ n ∧ constantOn u J) := by
    intro J hJ
    exact Finset.mem_filter.2 ⟨(hmem J hJ).1, (hmem J hJ).2.1⟩
  obtain ⟨-, -, -, -, hlam, hinj⟩ := dyadic_counts T hT1
  refine ⟨fun J hJ => (hmem J hJ).1, fun J hJ => (hmem J hJ).2.1.2, ?_⟩
  intro J hJ J' hJ' hne
  rcases hlam J (hdy J hJ) J' (hdy J' hJ') with h | h | h
  · exact absurd (hinj J (hdy J hJ) J' (hdy J' hJ')
      (le_antisymm h ((hmem J hJ).2.2 J' (hcand J' hJ') h))) hne
  · exact absurd (hinj J (hdy J hJ) J' (hdy J' hJ')
      (le_antisymm ((hmem J' hJ').2.2 J (hcand J hJ) h) h)) hne
  · exact h

/-- Numerical inequality from the proof of Lemma 4.5. -/
theorem L45_numeric {K T : ℕ} (hK : 2 ≤ K) (hT : K < T) (j : ℕ) (hj : 1 ≤ j) :
    2 / eta K T j + 2 * Real.log (3 / delta0 T) +
        2 * alpha T * Real.sqrt (T * Real.log (3 / delta0 T)) ≤ (K : ℝ) * T * eta K T j / 2 := by
  obtain ⟨hlog1, h8, -, h9, -, hpos, hmono, -, hKT1, -⟩ := constants_facts hK hT
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hTr : (3 : ℝ) ≤ T := by
    have : 3 ≤ T := by omega
    exact_mod_cast this
  have hL9 : (9 : ℝ) ≤ (L T : ℝ) := by exact_mod_cast h9
  have hLpos : (0 : ℝ) < L T := by linarith
  set s := Real.sqrt ((K : ℝ) * T) with hsdef
  have hKT0 : (0 : ℝ) ≤ (K : ℝ) * T := by positivity
  have hs2 : s ^ 2 = (K : ℝ) * T := Real.sq_sqrt hKT0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs24 : (2.4 : ℝ) ≤ s := by nlinarith
  have hη := hpos j
  set η := eta K T j with hηdef
  have hη1 : eta K T 1 ≤ η := hmono j hj
  have hX : (L T : ℝ) * s ≤ (K : ℝ) * T * η := by
    rw [← hKT1]
    exact mul_le_mul_of_nonneg_left hη1 hKT0
  -- L ≤ s η
  have hLs : (L T : ℝ) ≤ s * η := by
    have : (L T : ℝ) * s ≤ s * (s * η) := by nlinarith
    nlinarith
  -- (a) 2/η ≤ 2 s / L
  have ha : 2 / η ≤ 2 * s / L T := by
    rw [div_le_div_iff₀ hη hLpos]
    nlinarith
  -- (b) log(3/δ0) ≤ L/2
  have hδ : 3 / delta0 T = 3 * (T : ℝ) ^ 3 := by
    unfold delta0
    rw [zpow_neg, div_inv_eq_mul]
    norm_cast
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hTr
  have hb : Real.log (3 / delta0 T) ≤ (L T : ℝ) / 2 := by
    rw [hδ, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hb0 : 0 ≤ Real.log (3 / delta0 T) := by
    rw [hδ]; apply Real.log_nonneg
    have : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  -- (c) 2 α √(T ℓ) ≤ 2 s / L
  have hc : 2 * alpha T * Real.sqrt (T * Real.log (3 / delta0 T)) ≤ 2 * s / L T := by
    have hsq : Real.sqrt (T * Real.log (3 / delta0 T)) ≤ s * L T := by
      rw [show s * (L T : ℝ) = Real.sqrt ((s * L T) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, hs2]
      have : (T : ℝ) * Real.log (3 / delta0 T) ≤ T * L T := by
        apply mul_le_mul_of_nonneg_left _ hT0.le; linarith
      have hKL : 1 ≤ (K : ℝ) * L T := by nlinarith
      have : (T : ℝ) * L T ≤ (T * L T) * ((K : ℝ) * L T) :=
        le_mul_of_one_le_right (by positivity) hKL
      nlinarith
    unfold alpha
    calc 2 * (1 / (L T : ℝ) ^ 2) * Real.sqrt (T * Real.log (3 / delta0 T))
        ≤ 2 * (1 / (L T : ℝ) ^ 2) * (s * L T) := by
          apply mul_le_mul_of_nonneg_left hsq; positivity
      _ = 2 * s / L T := by field_simp
  -- combine: 4 s / L + L ≤ L s / 2 ≤ K T η / 2
  have hfin : 2 * s / L T + (L T : ℝ) + 2 * s / L T ≤ (L T : ℝ) * s / 2 := by
    rw [show 2 * s / L T + (L T : ℝ) + 2 * s / L T = (4 * s + (L T : ℝ) ^ 2) / L T by
      field_simp; ring]
    rw [div_le_iff₀ hLpos]
    have hL81 : (81 : ℝ) ≤ (L T : ℝ) ^ 2 := by nlinarith
    have h1 : 0 ≤ ((L T : ℝ) ^ 2 - 81) * (s / 2 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  linarith

end SwitchingRegret.Dyadic.L45

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.L45

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    (epochLaw T) {xi | (3 / 4 : ℝ) * W ell u j tau xi n - (K : ℝ) * T * eta K T j / 2 -
      4 * Gamma K T j tau xi > continuationCredit ell j tau xi n} ≤ ENNReal.ofReal (delta0 T) := by
  obtain ⟨hCm, -, -, -, -, hWm, hGm, -⟩ := cont_measurable (T := T) ell u j tau
  have hT1 : 1 ≤ T := by omega
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  set E : Set (EpochSeed T) := {xi | (3 / 4 : ℝ) * W ell u j tau xi n - (K : ℝ) * T * eta K T j / 2 -
      4 * Gamma K T j tau xi > continuationCredit ell j tau xi n} with hEdef
  have hE : MeasurableSet E :=
    measurableSet_lt (hCm n) ((((hWm n).const_mul _).sub measurable_const).sub (hGm.const_mul _))
  apply epochLaw_le_of_assemble E hE
  · -- invariance under threshold-preserving routing changes
    intro xi xi' hr hi
    have hc : ∀ t, cont ell j tau xi t = cont ell j tau xi' t := fun t =>
      (cont_path_eq ell j tau xi xi' hr (fun k => hi (.inl k)) t).2 hi
    have hrate : ∀ J, intervalRate K T j xi J = intervalRate K T j xi' J := by
      intro J; simp only [intervalRate, rateSeed, hi]
    have hc' : cont ell j tau xi = cont ell j tau xi' := funext hc
    have hr' : intervalRate K T j xi = intervalRate K T j xi' := funext hrate
    have hW : W ell u j tau xi n = W ell u j tau xi' n := by
      unfold W advantage; rw [hc', hr']
    have hG : Gamma K T j tau xi = Gamma K T j tau xi' := by
      simp only [Gamma, hrate]
    have hC : continuationCredit ell j tau xi n = continuationCredit ell j tau xi' n := by
      simp only [continuationCredit, hc]
    simp only [hEdef, Set.mem_setOf_eq, hW, hG, hC]
  · intro f hf
    set v0 : ChallengeSeed T := fun _ => 0
    -- advantages do not depend on the challenge seeds
    have hpath : ∀ (v : ChallengeSeed T) (J : Dyad T) (m : ℕ),
        advantage ell u j tau (assemble f v) J m = advantage ell u j tau (assemble f v0) J m := by
      intro v J m
      have h := fun t => (cont_path_eq ell j tau (assemble f v) (assemble f v0)
        (fun k => Iff.rfl) (fun k => rfl) t).1
      have hq : ∀ t, (cont ell j tau (assemble f v) t).state.q =
          (cont ell j tau (assemble f v0) t).state.q := fun t => (h t).1
      have hm : ∀ t, (cont ell j tau (assemble f v) t).main =
          (cont ell j tau (assemble f v0) t).main := fun t => (h t).2
      simp only [advantage, hq, hm]
    have hrate : ∀ (v : ChallengeSeed T) (J : Dyad T),
        intervalRate K T j (assemble f v) J = alpha T * eta K T j / f.rates J := fun v J => rfl
    set family := (cover T tau n u).filter (fun J =>
      4 * (L T : ℝ) ≤ intervalRate K T j (assemble f v0) J * advantage ell u j tau (assemble f v0) J n)
      with hfamdef
    have hadm : admissibleFamily tau u family :=
      L45_cover_admissible hT1 u tau n family (Finset.filter_subset _ _)
    have hTr : (3 : ℝ) ≤ T := by
      have : 3 ≤ T := by omega
      exact_mod_cast this
    have hδpos : 0 < delta0 T := by unfold delta0; positivity
    have hδlt : delta0 T < 1 := by
      unfold delta0
      rw [zpow_neg]
      apply inv_lt_one_of_one_lt₀
      have : (1 : ℝ) < (T : ℝ) ^ (3 : ℕ) := one_lt_pow₀ (by linarith) (by norm_num)
      exact_mod_cast this
    have hA2 := lemma_A_2 hK hT ell hell S hS u hu j tau hj htau f hf family hadm (delta0 T) hδpos hδlt
    refine le_trans (measure_mono ?_) hA2
    intro v hv
    simp only [hEdef, Set.mem_preimage, Set.mem_setOf_eq] at hv ⊢
    refine ⟨n, hn, ?_⟩
    -- W equals the family advantage
    have hW : W ell u j tau (assemble f v) n = familyAdvantage ell u j tau (assemble f v) family n := by
      simp only [W, familyAdvantage, hfamdef, Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro J _
      rw [hpath v J n, hrate v J, hrate v0 J]
    -- arm penalty is at most a quarter of the family advantage
    obtain ⟨-, h8, -, h9, -, hηpos, -, -, -, hlogL⟩ := constants_facts hK hT
    have hLpos : (0 : ℝ) < L T := by
      have : (9 : ℝ) ≤ (L T : ℝ) := by exact_mod_cast h9
      linarith
    have hαpos : 0 < alpha T := by unfold alpha; positivity
    have hlogarg : ∀ J : Dyad T,
        Real.log (6 * (T : ℝ) * K / (delta0 T * prior K T (some (u (first J))))) ≤ L T := by
      intro J
      have : 6 * (T : ℝ) * K / (delta0 T * prior K T (some (u (first J)))) =
          6 * (K : ℝ) ^ 2 * (T : ℝ) ^ 4 * (T + 1) := by
        have hK0 : (0 : ℝ) < K := by
          have : (2 : ℝ) ≤ K := by exact_mod_cast hK
          linarith
        have hT0 : (0 : ℝ) < T := by linarith
        simp only [prior, delta0, zpow_neg]
        field_simp
      rw [this]; exact hlogL
    have hpen : armPenalty (K := K) j (assemble f v) family
        (fun J => 6 * (T : ℝ) * K / (delta0 T * prior K T (some (u (first J))))) ≤
        familyAdvantage ell u j tau (assemble f v) family n / 4 := by
      simp only [armPenalty, familyAdvantage, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_le_sum
      intro J hJ
      have hJ' := (Finset.mem_filter.1 hJ).2
      rw [hrate v0 J] at hJ'
      rw [hpath v J n, hrate v J]
      have hr0 : 0 < f.rates J := (hf.2 J).1
      set r := alpha T * eta K T j / f.rates J with hr
      have hrpos : 0 < r := by rw [hr]; exact div_pos (mul_pos hαpos (hηpos j)) hr0
      set A := advantage ell u j tau (assemble f v0) J n
      have hl := hlogarg J
      calc alpha T / r * Real.log (6 * (T : ℝ) * K / (delta0 T * prior K T (some (u (first J)))))
          ≤ alpha T / r * L T := mul_le_mul_of_nonneg_left hl (by positivity)
        _ ≤ alpha T / r * (r * A / 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ = alpha T * A / 4 := by field_simp
    have hnum := L45_numeric hK hT j hj1
    linarith

