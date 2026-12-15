-- Prove2me | solution 1 for ReplicableDecisions.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:13:54.511659+00:00
-- url     : https://prove2.me/submissions/f74fe7e8-7c54-440f-b26d-c63d0dad6eb3

import Mathlib
import Definitions.hex_2b.hex_7b.Def_ReplicableDecisions_IsValid
import Definitions.hex_53.hex_c2.Def_ReplicableDecisions_IsMaxLikelihood
import Definitions.hex_d4.hex_4a.Def_ReplicableDecisions_weakGraph
import Definitions.hex_bc.hex_46.Def_ReplicableDecisions_boundary

open MeasureTheory

open ReplicableDecisions

theorem t36_prod_sqrt {Z : Type} [Fintype Z] (P Q : Z → ℝ) (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    (n : ℕ) :
    ∑ x : Fin n → Z, Real.sqrt (productLaw P x * productLaw Q x) =
      (∑ z, Real.sqrt (P z * Q z)) ^ n := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold productLaw
  rw [← Finset.prod_mul_distrib]
  rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun j _ => mul_nonneg (hP _) (hQ _))
    (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (Real.mul_self_sqrt (mul_nonneg (hP _) (hQ _))).symm

theorem t36_lin {X : Type*} [Fintype X] (p b : X → ℝ) (sp : ∑ x, p x = 1) (c : ℝ) :
    ∑ x, p x * (c + b x) = c + ∑ x, p x * b x := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sp, one_mul]

theorem t36_L1 {X : Type*} [Fintype X] (p b u : X → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (δ a : ℝ) (hb : ∑ x, p x * b x ≤ δ) (hu : ∀ x, u x ≤ a + b x) :
    ∑ x, p x * u x ≤ a + δ := by
  calc ∑ x, p x * u x ≤ ∑ x, p x * (a + b x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hu x) (hp x)
    _ = a + ∑ x, p x * b x := t36_lin p b sp a
    _ ≤ a + δ := by linarith

theorem t36_L2 {X : Type*} [Fintype X] (p b : X → ℝ) (u : X → X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (sp : ∑ x, p x = 1) (δ a : ℝ) (hb : ∑ x, p x * b x ≤ δ)
    (hu : ∀ x x', u x x' ≤ a + b x + b x') :
    ∑ x, ∑ x', p x * p x' * u x x' ≤ a + 2 * δ := by
  have h1 : ∀ x, ∑ x', p x * p x' * u x x' ≤ p x * ((a + δ) + b x) := by
    intro x
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hp x)
    have := t36_L1 p b (fun x' => u x x') hp sp δ (a + b x) hb (fun x' => hu x x')
    linarith
  calc ∑ x, ∑ x', p x * p x' * u x x' ≤ ∑ x, p x * ((a + δ) + b x) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = (a + δ) + ∑ x, p x * b x := t36_lin p b sp _
    _ ≤ a + 2 * δ := by linarith

open Classical in
theorem t36_mle {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z]
    (E : Experiment ι Z) (G : SimpleGraph ι) {r δ : ℝ} (hr : 0 < r) (hδ₀ : 0 < δ)
    (hG : strictGraph E r ≤ G) {n : ℕ}
    (hn : Real.log ((Fintype.card ι : ℝ) / δ) / r ^ 2 ≤ n) (mle : (Fin n → Z) → ι)
    (hmle : IsMaxLikelihood E mle) (i : ι) :
    ∑ x : Fin n → Z, productLaw (E.P i) x * (if mle x ∈ closedNbhd G i then (0 : ℝ) else 1) ≤ δ := by
  have hM : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hnn : ∀ j (x : Fin n → Z), 0 ≤ productLaw (E.P j) x :=
    fun j x => Finset.prod_nonneg fun _ _ => (E.mem_simplex j).1 _
  set far : Finset ι := Finset.univ.filter (fun j => r ≤ hellinger (E.P i) (E.P j)) with hfar
  have h1 : ∀ x : Fin n → Z,
      productLaw (E.P i) x * (if mle x ∈ closedNbhd G i then (0 : ℝ) else 1) ≤
        ∑ j ∈ far, Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x) := by
    intro x
    have hsnn : ∀ j ∈ far, 0 ≤ Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x) :=
      fun j _ => Real.sqrt_nonneg _
    by_cases hx : mle x ∈ closedNbhd G i
    · rw [if_pos hx, mul_zero]; exact Finset.sum_nonneg hsnn
    · rw [if_neg hx, mul_one]
      have hmem : mle x ∈ far := by
        rw [hfar, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        push_neg at hlt
        apply hx
        by_cases hij : mle x = i
        · exact Or.inl hij
        · exact Or.inr (hG ⟨fun h => hij h.symm, hlt⟩)
      refine le_trans ?_ (Finset.single_le_sum hsnn hmem)
      apply Real.le_sqrt_of_sq_le
      have := hmle x i
      nlinarith [hnn i x]
  have h2 : ∀ j ∈ far, (∑ z, Real.sqrt (E.P i z * E.P j z)) ^ n ≤ δ / Fintype.card ι := by
    intro j hj
    rw [hfar, Finset.mem_filter] at hj
    have hj := hj.2
    have hsq : r ^ 2 ≤ hellingerSq (E.P i) (E.P j) := by
      by_contra hlt
      push_neg at hlt
      have := (Real.sqrt_lt' hr).mpr hlt
      unfold hellinger at hj
      linarith
    unfold hellingerSq FuchsVdGraaf.bhattacharyya at hsq
    have hbc0 : 0 ≤ ∑ z, Real.sqrt (E.P i z * E.P j z) :=
      Finset.sum_nonneg fun z _ => Real.sqrt_nonneg _
    have hexp : ∑ z, Real.sqrt (E.P i z * E.P j z) ≤ Real.exp (-(r ^ 2)) := by
      have := Real.add_one_le_exp (-(r ^ 2))
      linarith
    calc (∑ z, Real.sqrt (E.P i z * E.P j z)) ^ n ≤ Real.exp (-(r ^ 2)) ^ n :=
          pow_le_pow_left₀ hbc0 hexp n
      _ = Real.exp (-(n * r ^ 2)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log ((Fintype.card ι : ℝ) / δ)) := by
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ (by positivity)] at hn
          linarith
      _ = δ / Fintype.card ι := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc ∑ x : Fin n → Z, productLaw (E.P i) x * (if mle x ∈ closedNbhd G i then (0 : ℝ) else 1)
      ≤ ∑ x : Fin n → Z, ∑ j ∈ far, Real.sqrt (productLaw (E.P i) x * productLaw (E.P j) x) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ j ∈ far, (∑ z, Real.sqrt (E.P i z * E.P j z)) ^ n := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact t36_prod_sqrt _ _ (E.mem_simplex i).1 (E.mem_simplex j).1 n
    _ ≤ ∑ j ∈ far, δ / Fintype.card ι := Finset.sum_le_sum h2
    _ = far.card * (δ / Fintype.card ι) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * (δ / Fintype.card ι) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_univ far
    _ = δ := by field_simp

theorem solution {ι : Type*} {Z : Type} {Y : Type*} [Fintype ι] [Fintype Z]
    [Fintype Y] (E : Experiment ι Z) (Γ : ι → Set Y) (hΓ : ∀ i, (Γ i).Nonempty)
    (G : SimpleGraph ι) {r δ : ℝ} (hr : 0 < r) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hG : strictGraph E r ≤ G) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ι → Y) (hf : ∀ i y, MeasurableSet {ω | f ω i = y}) {n : ℕ}
    (hn : Real.log ((Fintype.card ι : ℝ) / δ) / r ^ 2 ≤ n) (mle : (Fin n → Z) → ι)
    (hmle : IsMaxLikelihood E mle) (i : ι) (η : ℝ) :
    (μ.real {ω | i ∈ badSet G Γ (f ω)} ≤ η →
        err E Γ μ (fun x ω => f ω (mle x)) i ≤ η + δ ∧
          rep E μ (fun x ω => f ω (mle x)) i ≤ η + 2 * δ) ∧
      ((∀ ω, NeighborhoodCorrect G Γ (f ω)) → μ.real {ω | i ∈ boundary G (f ω)} ≤ η →
        err E Γ μ (fun x ω => f ω (mle x)) i ≤ δ ∧
          rep E μ (fun x ω => f ω (mle x)) i ≤ η + 2 * δ) := by
  classical
  have hb := t36_mle E G hr hδ₀ hG hn mle hmle i
  have hp : ∀ x : Fin n → Z, 0 ≤ productLaw (E.P i) x :=
    fun x => Finset.prod_nonneg fun _ _ => (E.mem_simplex i).1 _
  have sp : ∑ x : Fin n → Z, productLaw (E.P i) x = 1 := by
    unfold productLaw
    rw [← Fintype.sum_pow, (E.mem_simplex i).2, one_pow]
  have hle1 : ∀ s : Set Ω, μ.real s ≤ 1 := fun s => measureReal_le_one
  have hrepsub : ∀ x x', mle x ∈ closedNbhd G i → mle x' ∈ closedNbhd G i →
      {ω | f ω (mle x) ≠ f ω (mle x')} ⊆ {ω | i ∈ boundary G (f ω)} := by
    intro x x' hx hx' ω hω
    by_contra hnot
    have h1 : f ω (mle x) = f ω i := by
      by_contra h; exact hnot ⟨mle x, hx, h⟩
    have h2 : f ω (mle x') = f ω i := by
      by_contra h; exact hnot ⟨mle x', hx', h⟩
    exact hω (h1.trans h2.symm)
  have hrep : ∀ a : ℝ, μ.real {ω | i ∈ boundary G (f ω)} ≤ a →
      rep E μ (fun x ω => f ω (mle x)) i ≤ a + 2 * δ := by
    intro a ha
    have ha0 : 0 ≤ a := le_trans measureReal_nonneg ha
    unfold rep
    refine t36_L2 _ (fun x => if mle x ∈ closedNbhd G i then (0 : ℝ) else 1) _ hp sp δ a hb ?_
    intro x x'
    by_cases hx : mle x ∈ closedNbhd G i <;> by_cases hx' : mle x' ∈ closedNbhd G i
    · simp only [hx, hx', if_true, add_zero]
      exact (measureReal_mono (hrepsub x x' hx hx')).trans ha
    · simp only [hx, hx', if_true, if_false, add_zero]
      linarith [hle1 {ω | f ω (mle x) ≠ f ω (mle x')}]
    · simp only [hx, hx', if_true, if_false, add_zero]
      linarith [hle1 {ω | f ω (mle x) ≠ f ω (mle x')}]
    · simp only [hx, hx', if_false]
      linarith [hle1 {ω | f ω (mle x) ≠ f ω (mle x')}]
  have hbdsub : {ω | i ∈ boundary G (f ω)} ⊆ {ω | i ∈ badSet G Γ (f ω)} :=
    fun ω hω => Or.inl hω
  constructor
  · intro hη
    have hη0 : 0 ≤ η := le_trans measureReal_nonneg hη
    refine ⟨?_, hrep η ((measureReal_mono hbdsub).trans hη)⟩
    unfold err
    refine t36_L1 _ (fun x => if mle x ∈ closedNbhd G i then (0 : ℝ) else 1) _ hp sp δ η hb ?_
    intro x
    by_cases hx : mle x ∈ closedNbhd G i
    · simp only [hx, if_true, add_zero]
      refine (measureReal_mono ?_).trans hη
      intro ω hω
      by_contra hnot
      have hnb : i ∉ boundary G (f ω) := fun h => hnot (Or.inl h)
      have hcor : f ω i ∈ Γ i := by
        by_contra h; exact hnot (Or.inr h)
      have h1 : f ω (mle x) = f ω i := by
        by_contra h; exact hnb ⟨mle x, hx, h⟩
      exact hω (by show f ω (mle x) ∈ Γ i; rw [h1]; exact hcor)
    · simp only [hx, if_false]
      linarith [hle1 {ω | f ω (mle x) ∉ Γ i}]
  · intro hNC hη
    refine ⟨?_, hrep η hη⟩
    unfold err
    have := t36_L1 _ (fun x => if mle x ∈ closedNbhd G i then (0 : ℝ) else 1)
      (fun x => μ.real {ω | f ω (mle x) ∉ Γ i}) hp sp δ 0 hb ?_
    · linarith
    · intro x
      by_cases hx : mle x ∈ closedNbhd G i
      · simp only [hx, if_true, add_zero]
        have : {ω | f ω (mle x) ∉ Γ i} = ∅ := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact hNC ω i (mle x) hx
        rw [this]; simp
      · simp only [hx, if_false]
        linarith [hle1 {ω | f ω (mle x) ∉ Γ i}]
