-- Prove2me | solution 1 for FulfillFlex.cost_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T23:07:54.656278+00:00
-- url     : https://prove2.me/submissions/3efa3334-9e29-4abe-9bc7-6c33dc214900

import Mathlib
import Definitions.hex_5c.hex_1a.Def_FulfillFlex_Assumption1
import Definitions.hex_40.hex_15.Def_FulfillFlex_Assumption2
import Definitions.hex_82.hex_47.Def_FulfillFlex_IsDLPOptimal
import Definitions.hex_79.hex_a6.Def_FulfillFlex_meanDemand
import Definitions.hex_7d.hex_b7.Def_FulfillFlex_expectedCost
import Theorems.hex_f8.hex_37.Thm_FulfillFlex_lemma_8_consequence
import Theorems.hex_f0.hex_d2.Thm_FulfillFlex_local_spillover_fulfillment
import Theorems.hex_44.hex_d7.Thm_FulfillFlex_lost_sales_bound

open scoped ENNReal
open FulfillFlex

private lemma finiteMean_of_finiteSecondMoment {N : ℕ} {ν : PMF (DC N → ℕ)}
    (hν : FiniteSecondMoment ν) : FiniteMean ν := by
  intro j
  have hle : ∑' d, ν d * (d j : ℝ≥0∞) ≤ ∑' d, ν d * ((d j : ℝ≥0∞)) ^ 2 := by
    apply ENNReal.tsum_le_tsum
    intro d
    gcongr
    have hnat : d j ≤ d j * d j := Nat.le_mul_self (d j)
    have hcast : (d j : ℝ≥0∞) ≤ ((d j * d j : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hnat
    simpa [sq] using hcast
  exact ne_top_of_le_ne_top (hν j) hle

private lemma run_spill_eq_zero_of_not_mem {N : ℕ} {A : Set (DC N × DC N)}
    {c : DC N → DC N → ℝ} {θ : DC N → DC N → ℝ} {r : DC N → ℝ} (w : List (DC N × Bool)) :
    ∀ u v, (u, v) ∉ A → (run A c θ r w).spill u v = 0 := by
  unfold run
  suffices h : ∀ s : State N, (∀ u v, (u, v) ∉ A → s.spill u v = 0) →
      ∀ u v, (u, v) ∉ A → (w.foldl (step A c θ) s).spill u v = 0 by
    exact h (initState r) (fun _ _ _ => rfl)
  induction w with
  | nil => intro s hs; exact hs
  | cons a w' ih =>
    intro s hs
    apply ih
    intro u v huv
    unfold step
    split_ifs with h1 h2
    · exact hs u v huv
    · exact hs u v huv
    · cases hsrc : lowestCostSource c a.1 (eligible A θ s a.1) with
      | none => exact hs u v huv
      | some k =>
        have hk_mem : k ∈ eligible A θ s a.1 := by
          unfold lowestCostSource at hsrc
          split_ifs at hsrc with hne
          · injection hsrc with hk
            rw [← hk]
            exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ hne)
        simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
        simp only [State.fillSpill]
        by_cases huk : u = k
        · subst huk
          by_cases hva : v = a.1
          · subst hva; exact (huv hk_mem.2.1).elim
          · simp [Function.update_of_ne hva, hs u v huv]
        · simp [Function.update_of_ne huk, hs u v huv]

private lemma dlpValue_eq_of_isDLPOptimal {N : ℕ} {A : Set (DC N × DC N)}
    {c : DC N → DC N → ℝ} {p : DC N → ℝ} {α : DC N → unitInterval} {m r : DC N → ℝ}
    {f : DC N → DC N → ℝ} {l : DC N → ℝ} (hopt : IsDLPOptimal A c p α m r f l) :
    dlpValue A c p α m r = dlpObjective c p f l := by
  unfold dlpValue
  apply IsLeast.csInf_eq
  refine ⟨⟨f, l, hopt.1, rfl⟩, ?_⟩
  rintro v ⟨f', l', hf', rfl⟩
  exact hopt.2 f' l' hf'

private lemma expectation_finset_sum {X ι : Type} (P : PMF X) (s : Finset ι)
    (g : ι → X → ℝ≥0∞) :
    expectation P (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expectation P (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [expectation]
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    unfold expectation
    simp_rw [mul_add]
    rw [ENNReal.tsum_add]
    exact congrArg (_ + ·) ih

private lemma expectation_const_mul {X : Type} (P : PMF X) (a : ℝ≥0∞) (g : X → ℝ≥0∞) :
    expectation P (fun x => a * g x) = a * expectation P g := by
  unfold expectation
  have : ∀ x, P x * (a * g x) = a * (P x * g x) := fun x => by ring
  simp_rw [this]
  rw [ENNReal.tsum_mul_left]

theorem solution {N : ℕ} (A : Set (DC N × DC N)) (c : DC N → DC N → ℝ)
    (p : DC N → ℝ) (α : DC N → unitInterval) (b : DC N → ℝ) (ν : PMF (DC N → ℕ))
    (hdiag : ∀ j, (j, j) ∈ A) (hA1 : Assumption1 A c p) (hA2 : Assumption2 A c)
    (hb : ∀ j, 0 ≤ b j) (hν : FiniteSecondMoment ν) :
    ∃ M : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ θ : DC N → DC N → ℝ,
      expectedCost ν α A c p θ ((T : ℝ) • b) T
        ≤ ENNReal.ofReal
            (dlpValue A c p α ((T : ℝ) • meanDemand ν) ((T : ℝ) • b) + M * √(T : ℝ)) := by
  classical
  have hν_mean : FiniteMean ν := finiteMean_of_finiteSecondMoment hν
  obtain ⟨M₀, hlost⟩ := lost_sales_bound A c p α b ν hdiag hA1 hb hν
  let M₁ : ℝ := max M₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₀_le : M₀ ≤ M₁ := le_max_left _ _
  refine ⟨∑ j, p j * M₁, fun T hT => ?_⟩
  let m : DC N → ℝ := (T : ℝ) • meanDemand ν
  let r : DC N → ℝ := (T : ℝ) • b
  have hm : ∀ j, 0 ≤ m j := fun j => mul_nonneg (Nat.cast_nonneg T) ENNReal.toReal_nonneg
  have hr : ∀ j, 0 ≤ r j := fun j => mul_nonneg (Nat.cast_nonneg T) (hb j)
  obtain ⟨f, l, hf⟩ := lemma_8_consequence A c p α m r hdiag hA1 hA2 hm hr
  refine ⟨f, ?_⟩
  obtain ⟨hloc, hsp⟩ := local_spillover_fulfillment A c p α b ν hdiag hA1 hb hν_mean T hT f l hf
  have hlostT := hlost T hT f l hf
  let c' : DC N → DC N → ℝ := fun u v => if (u, v) ∈ A then c u v else 0
  have hc'_nn : ∀ u v, 0 ≤ c' u v := by
    intro u v
    by_cases huv : (u, v) ∈ A
    · simp only [c', huv, ↓reduceIte]
      exact le_trans (le_of_lt (hA1.local_pos v)) (hA1.local_le_link u v huv)
    · simp [c', huv]
  have hc_diag_nn : ∀ j, 0 ≤ c j j := fun j => le_of_lt (hA1.local_pos j)
  have hp_nn : ∀ j, 0 ≤ p j := fun j => le_trans (hc_diag_nn j) (hA1.local_le_lost j)
  have hpath_eq : ∀ w : List (DC N × Bool),
      ENNReal.ofReal (pathCost c p (run A c f r w)) =
      (∑ j, ENNReal.ofReal (c j j) * ((run A c f r w).localFill j : ℝ≥0∞)) +
      (∑ j', ∑ j ∈ Finset.univ.erase j',
        ENNReal.ofReal (c' j' j) * ((run A c f r w).spill j' j : ℝ≥0∞)) +
      (∑ j, ENNReal.ofReal (p j) * ((run A c f r w).lost j : ℝ≥0∞)) := by
    intro w
    let s := run A c f r w
    have hsp_eq : ∑ j', ∑ j ∈ Finset.univ.erase j', c j' j * (s.spill j' j : ℝ) =
        ∑ j', ∑ j ∈ Finset.univ.erase j', c' j' j * (s.spill j' j : ℝ) := by
      apply Finset.sum_congr rfl; intro j' _
      apply Finset.sum_congr rfl; intro j _
      by_cases hmem : (j', j) ∈ A
      · simp [c', hmem]
      · have hz := run_spill_eq_zero_of_not_mem (A := A) (c := c) (θ := f) (r := r) w j' j hmem
        simp [s, c', hmem, hz]
    unfold pathCost
    rw [hsp_eq]
    have hnn1 : 0 ≤ ∑ j, c j j * (s.localFill j : ℝ) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc_diag_nn j) (Nat.cast_nonneg _)
    have hnn2 : 0 ≤ ∑ j', ∑ j ∈ Finset.univ.erase j', c' j' j * (s.spill j' j : ℝ) :=
      Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hc'_nn j' j) (Nat.cast_nonneg _)
    have hnn3 : 0 ≤ ∑ j, p j * (s.lost j : ℝ) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
        ENNReal.ofReal_add hnn1 hnn2,
        ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hc_diag_nn j) (Nat.cast_nonneg _)),
        ENNReal.ofReal_sum_of_nonneg (fun j' _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hc'_nn j' j) (Nat.cast_nonneg _)),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hp_nn j) (Nat.cast_nonneg _))]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro j _
        rw [ENNReal.ofReal_mul (hc_diag_nn j), ENNReal.ofReal_natCast]
      · apply Finset.sum_congr rfl; intro j' _
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hc'_nn j' j) (Nat.cast_nonneg _))]
        apply Finset.sum_congr rfl; intro j _
        rw [ENNReal.ofReal_mul (hc'_nn j' j), ENNReal.ofReal_natCast]
    · apply Finset.sum_congr rfl; intro j _
      rw [ENNReal.ofReal_mul (hp_nn j), ENNReal.ofReal_natCast]
  unfold expectedCost
  change expectation (horizonLaw ν α T) (fun w => ENNReal.ofReal (pathCost c p (run A c f r w))) ≤ _
  simp_rw [hpath_eq]
  have hexp_add : ∀ g₁ g₂ : List (DC N × Bool) → ℝ≥0∞,
      expectation (horizonLaw ν α T) (fun w => g₁ w + g₂ w) =
      expectation (horizonLaw ν α T) g₁ + expectation (horizonLaw ν α T) g₂ := by
    intro g₁ g₂; unfold expectation; simp_rw [mul_add]; exact ENNReal.tsum_add
  rw [hexp_add, hexp_add,
      expectation_finset_sum, expectation_finset_sum, expectation_finset_sum]
  have h1 : ∑ j, expectation (horizonLaw ν α T)
        (fun w => ENNReal.ofReal (c j j) * ((run A c f r w).localFill j : ℝ≥0∞)) ≤
      ∑ j, ENNReal.ofReal (c j j * f j j) := by
    apply Finset.sum_le_sum; intro j _
    rw [expectation_const_mul, ENNReal.ofReal_mul (hc_diag_nn j)]
    gcongr
    exact hloc j
  have h2 : ∑ j', expectation (horizonLaw ν α T)
        (fun w => ∑ j ∈ Finset.univ.erase j',
          ENNReal.ofReal (c' j' j) * ((run A c f r w).spill j' j : ℝ≥0∞)) ≤
      ∑ j', ∑ j ∈ Finset.univ.erase j', ENNReal.ofReal (c' j' j * f j' j) := by
    apply Finset.sum_le_sum; intro j' _
    rw [expectation_finset_sum]
    apply Finset.sum_le_sum; intro j hj
    have hne : j' ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [expectation_const_mul, ENNReal.ofReal_mul (hc'_nn j' j)]
    gcongr
    exact hsp j' j hne
  have h3 : ∑ j, expectation (horizonLaw ν α T)
        (fun w => ENNReal.ofReal (p j) * ((run A c f r w).lost j : ℝ≥0∞)) ≤
      ∑ j, ENNReal.ofReal (p j * (l j + M₁ * √(T : ℝ))) := by
    apply Finset.sum_le_sum; intro j _
    rw [expectation_const_mul, ENNReal.ofReal_mul (hp_nn j)]
    gcongr
    have hle : l j + M₀ * √(T : ℝ) ≤ l j + M₁ * √(T : ℝ) := by
      have hsqrt : 0 ≤ √(T : ℝ) := Real.sqrt_nonneg _
      nlinarith
    exact le_trans (hlostT j) (ENNReal.ofReal_le_ofReal hle)
  have htot := add_le_add (add_le_add h1 h2) h3
  refine le_trans htot ?_
  have hsum1 : ∑ j, ENNReal.ofReal (c j j * f j j) = ENNReal.ofReal (∑ j, c j j * f j j) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hc_diag_nn j) (hf.1.1.flow_nonneg j j)).symm
  have hsum2 : ∑ j', ∑ j ∈ Finset.univ.erase j', ENNReal.ofReal (c' j' j * f j' j) =
      ENNReal.ofReal (∑ j', ∑ j ∈ Finset.univ.erase j', c' j' j * f j' j) := by
    have hin : ∀ j', ∑ j ∈ Finset.univ.erase j', ENNReal.ofReal (c' j' j * f j' j) =
        ENNReal.ofReal (∑ j ∈ Finset.univ.erase j', c' j' j * f j' j) := fun j' =>
      (ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (hc'_nn j' j) (hf.1.1.flow_nonneg j' j)).symm
    simp_rw [hin]
    exact (ENNReal.ofReal_sum_of_nonneg fun j' _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hc'_nn j' j) (hf.1.1.flow_nonneg j' j)).symm
  have hsum3 : ∑ j, ENNReal.ofReal (p j * (l j + M₁ * √(T : ℝ))) =
      ENNReal.ofReal (∑ j, p j * (l j + M₁ * √(T : ℝ))) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (hp_nn j) (add_nonneg (hf.1.1.lost_nonneg j)
        (mul_nonneg hM₁_nn (Real.sqrt_nonneg _)))).symm
  rw [hsum1, hsum2, hsum3]
  have hnn_a : 0 ≤ ∑ j, c j j * f j j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc_diag_nn j) (hf.1.1.flow_nonneg j j)
  have hnn_b : 0 ≤ ∑ j', ∑ j ∈ Finset.univ.erase j', c' j' j * f j' j :=
    Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hc'_nn j' j) (hf.1.1.flow_nonneg j' j)
  have hnn_c : 0 ≤ ∑ j, p j * (l j + M₁ * √(T : ℝ)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j)
      (add_nonneg (hf.1.1.lost_nonneg j) (mul_nonneg hM₁_nn (Real.sqrt_nonneg _)))
  rw [← ENNReal.ofReal_add hnn_a hnn_b, ← ENNReal.ofReal_add (add_nonneg hnn_a hnn_b) hnn_c]
  apply le_of_eq
  congr 1
  rw [dlpValue_eq_of_isDLPOptimal hf.1]
  unfold dlpObjective
  have hcf_eq : ∑ j', ∑ j ∈ Finset.univ.erase j', c' j' j * f j' j =
      ∑ j', ∑ j ∈ Finset.univ.erase j', c j' j * f j' j := by
    apply Finset.sum_congr rfl; intro j' _
    apply Finset.sum_congr rfl; intro j _
    by_cases hmem : (j', j) ∈ A
    · simp [c', hmem]
    · simp [c', hmem, hf.1.1.link j' j hmem]
  rw [hcf_eq]
  have hsplit : ∑ j', ∑ j, c j' j * f j' j =
      (∑ j', c j' j' * f j' j') + ∑ j', ∑ j ∈ Finset.univ.erase j', c j' j * f j' j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j' _
    exact (Finset.add_sum_erase Finset.univ (fun j => c j' j * f j' j) (Finset.mem_univ j')).symm
  have hpl : ∑ j, p j * (l j + M₁ * √(T : ℝ)) =
      (∑ j, p j * l j) + (∑ j, p j * M₁) * √(T : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hpl, Finset.sum_add_distrib, hsplit]
  ring
