-- Prove2me | solution 1 for FoundationsML.MultiClass.slot_symmetrization_bound_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:29:11.799326+00:00
-- url     : https://prove2.me/submissions/3625bf4f-081f-474e-8636-c43eff6bc469

import Mathlib
import Theorems.hex_33.hex_20.Thm_RadGauss_RiskBound_mcdiarmid_inequality

open MeasureTheory

namespace AST3

/-- sign of a Rademacher variable encoded by a boolean -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]

/-- a sup over a set approximated by a countable subset is measurable -/
lemma sup_meas {P α : Type*} [MeasurableSpace α] (Θ Θ0 : Set P) (hΘ0 : Θ0.Countable)
    (hsub : Θ0 ⊆ Θ) (hne : Θ.Nonempty) (F : P → α → ℝ) (hF : ∀ p ∈ Θ0, Measurable (F p))
    (C : ℝ) (hC : ∀ p ∈ Θ, ∀ x, F p x ≤ C)
    (hne0 : Θ0.Nonempty)
    (happ : ∀ p ∈ Θ, ∀ x, ∀ ε > 0, ∃ q ∈ Θ0, F p x ≤ F q x + ε) :
    Measurable (fun x => sSup ((fun p => F p x) '' Θ)) := by
  obtain ⟨p0, hp0⟩ := hne
  have heq : (fun x => sSup ((fun p => F p x) '' Θ)) =
      fun x => ⨆ q : Θ0, F q x := by
    funext x
    rw [← sSup_image' (s := Θ0) (f := fun p => F p x)]
    have hbdd0 : BddAbove ((fun p => F p x) '' Θ0) :=
      ⟨C, by rintro _ ⟨p, hp, rfl⟩; exact hC p (hsub hp) x⟩
    have hbdd : BddAbove ((fun p => F p x) '' Θ) :=
      ⟨C, by rintro _ ⟨p, hp, rfl⟩; exact hC p hp x⟩
    apply le_antisymm
    · apply csSup_le (Set.Nonempty.image _ ⟨p0, hp0⟩)
      rintro _ ⟨p, hp, rfl⟩
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨q, hq, hpq⟩ := happ p hp x ε hε
      exact hpq.trans (add_le_add_left (le_csSup hbdd0 ⟨q, hq, rfl⟩) _)
    · exact csSup_le_csSup hbdd (Set.Nonempty.image _ hne0) (Set.image_mono hsub)
  rw [heq]
  have : Countable Θ0 := hΘ0.to_subtype
  exact Measurable.iSup fun q => hF q q.2

lemma sup_le_sup_add {P : Type*} (Θ : Set P) (hne : Θ.Nonempty) (F G : P → ℝ)
    (hG : BddAbove (G '' Θ)) (c : ℝ) (h : ∀ p ∈ Θ, F p ≤ G p + c) :
    sSup (F '' Θ) ≤ sSup (G '' Θ) + c := by
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  exact (h p hp).trans (add_le_add_left (le_csSup hG ⟨p, hp, rfl⟩) _)

lemma sup_add_le {P : Type*} (Θ : Set P) (hne : Θ.Nonempty) (F G : P → ℝ)
    (hF : BddAbove (F '' Θ)) (hG : BddAbove (G '' Θ)) :
    sSup ((fun p => F p + G p) '' Θ) ≤ sSup (F '' Θ) + sSup (G '' Θ) := by
  apply csSup_le (hne.image _)
  rintro _ ⟨p, hp, rfl⟩
  exact add_le_add (le_csSup hF ⟨p, hp, rfl⟩) (le_csSup hG ⟨p, hp, rfl⟩)

lemma abs_sup_sub_sup_le {P : Type*} (Θ : Set P) (hne : Θ.Nonempty) (F G : P → ℝ)
    (hF : BddAbove (F '' Θ)) (hG : BddAbove (G '' Θ)) (c : ℝ)
    (h : ∀ p ∈ Θ, |F p - G p| ≤ c) :
    |sSup (F '' Θ) - sSup (G '' Θ)| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · have := sup_le_sup_add Θ hne F G hG c (fun p hp => by
      have := (abs_sub_le_iff.1 (h p hp)).1; linarith)
    linarith
  · have := sup_le_sup_add Θ hne G F hF c (fun p hp => by
      have := (abs_sub_le_iff.1 (h p hp)).2; linarith)
    linarith

/-- average of terms bounded by `c` is bounded by `c` -/
lemma abs_avg_le {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) (c : ℝ) (h : ∀ i, |g i| ≤ c) :
    |(1 / (m : ℝ)) * ∑ i, g i| ≤ c := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  have : |∑ i, g i| ≤ m * c := by
    calc |∑ i, g i| ≤ ∑ i, |g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, c := Finset.sum_le_sum fun i _ => h i
      _ = m * c := by simp
  calc 1 / (m : ℝ) * |∑ i, g i| ≤ 1 / m * (m * c) := by gcongr
    _ = c := by field_simp

lemma int_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using h x)

lemma bdd_of_le {P : Type*} (Θ : Set P) (F : P → ℝ) (C : ℝ) (h : ∀ p ∈ Θ, F p ≤ C) :
    BddAbove (F '' Θ) := ⟨C, by rintro _ ⟨p, hp, rfl⟩; exact h p hp⟩

lemma avg_sub {m : ℕ} (g h : Fin m → ℝ) :
    (1 / (m : ℝ)) * ∑ i, g i - (1 / (m : ℝ)) * ∑ i, h i = (1 / (m : ℝ)) * ∑ i, (g i - h i) := by
  rw [Finset.sum_sub_distrib, mul_sub]

lemma avg_le_avg_add {m : ℕ} (hm : 0 < m) (g h : Fin m → ℝ) (c : ℝ) (hc : ∀ i, |g i - h i| ≤ c) :
    (1 / (m : ℝ)) * ∑ i, g i ≤ (1 / (m : ℝ)) * ∑ i, h i + c := by
  have := abs_avg_le hm (fun i => g i - h i) c hc
  rw [← avg_sub] at this
  linarith [(abs_le.1 this).2]

/-- coordinatewise exchange of the sample and the ghost sample where `τ i = false` -/
def swapT {X : Type*} {m : ℕ} (τ : Fin m → Bool) (Z : (Fin m → X) × (Fin m → X)) :
    (Fin m → X) × (Fin m → X) :=
  (fun i => if τ i then Z.1 i else Z.2 i, fun i => if τ i then Z.2 i else Z.1 i)

lemma swapT_mp {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {m : ℕ} (τ : Fin m → Bool) :
    MeasurePreserving (swapT τ) ((Measure.pi fun _ : Fin m => D).prod (Measure.pi fun _ : Fin m => D))
      ((Measure.pi fun _ : Fin m => D).prod (Measure.pi fun _ : Fin m => D)) := by
  have hE := measurePreserving_arrowProdEquivProdArrow X X (Fin m) (fun _ => D) (fun _ => D)
  let g : Fin m → X × X → X × X := fun i => if τ i then id else Prod.swap
  have hg : ∀ i, MeasurePreserving (g i) (D.prod D) (D.prod D) := by
    intro i
    by_cases h : τ i
    · simp only [g, h, if_true]; exact MeasurePreserving.id _
    · simp only [g, h]; exact Measure.measurePreserving_swap
  have hG := measurePreserving_pi (fun _ : Fin m => D.prod D) (fun _ => D.prod D) hg
  have hc := hE.comp (hG.comp (MeasurePreserving.symm _ hE))
  convert hc using 1
  funext Z
  simp only [swapT, Function.comp_apply, MeasurableEquiv.arrowProdEquivProdArrow,
    MeasurableEquiv.coe_mk, MeasurableEquiv.symm_mk, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, g]
  ext i <;> by_cases h : τ i <;> simp [h]

/-- the symmetrized term -/
noncomputable def termT {X P : Type*} {m : ℕ} (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (τ : Fin m → Bool)
    (p : P) (Z : (Fin m → X) × (Fin m → X)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i, (if τ i then (1 : ℝ) else -1) *
    (ℓ p (Sum.inr i) (Z.2 i) - ℓ p (Sum.inl i) (Z.1 i))

lemma termT_swap {X P : Type*} {m : ℕ} (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (τ : Fin m → Bool)
    (p q : P) (hq : ∀ i,
      ℓ q (Sum.inl i) = ℓ p (if τ i then Sum.inl i else Sum.inr i) ∧
      ℓ q (Sum.inr i) = ℓ p (if τ i then Sum.inr i else Sum.inl i))
    (Z : (Fin m → X) × (Fin m → X)) :
    termT ℓ τ q Z = termT ℓ (fun _ => true) p (swapT τ Z) ∧
    termT ℓ (fun _ => true) q (swapT τ Z) = termT ℓ τ p Z := by
  constructor
  all_goals
    unfold termT
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨ha, hb⟩ := hq i
    cases h : τ i
    · simp only [h] at ha hb
      simp [swapT, h, ha, hb]
    · simp only [h] at ha hb
      simp [swapT, h, ha, hb]

/-- pointwise approximating sequences give simultaneous approximation at finitely many points -/
lemma approx_at {X P ι : Type*} [Finite ι] {m : ℕ} (Θ Θ0 : Set P)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (h3 : ∀ p ∈ Θ, ∃ q : ℕ → P, (∀ n, q n ∈ Θ0) ∧
      (∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x))) ∧
      Filter.Tendsto (fun n => e (q n)) Filter.atTop (nhds (e p)))
    (p : P) (hp : p ∈ Θ) (pts : ι → (Fin m ⊕ Fin m) × X) (ε : ℝ) (hε : 0 < ε) :
    ∃ q ∈ Θ0, (∀ j, |ℓ q (pts j).1 (pts j).2 - ℓ p (pts j).1 (pts j).2| ≤ ε) ∧
      |e q - e p| ≤ ε := by
  obtain ⟨q, hq, hl, he⟩ := h3 p hp
  have h1 : ∀ᶠ n in Filter.atTop,
      ∀ j, |ℓ (q n) (pts j).1 (pts j).2 - ℓ p (pts j).1 (pts j).2| ≤ ε := by
    rw [Filter.eventually_all]
    intro j
    exact (Metric.tendsto_nhds.1 (hl (pts j).1 (pts j).2) ε hε).mono fun n hn => by
      rw [Real.dist_eq] at hn; exact hn.le
  have h2 : ∀ᶠ n in Filter.atTop, |e (q n) - e p| ≤ ε :=
    (Metric.tendsto_nhds.1 he ε hε).mono fun n hn => by rw [Real.dist_eq] at hn; exact hn.le
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact ⟨q n, hq n, hn1, hn2⟩

lemma Θ0_ne {P : Type*} {X : Type*} {m : ℕ} (Θ Θ0 : Set P) (hΘ : Θ.Nonempty)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (h3 : ∀ p ∈ Θ, ∃ q : ℕ → P, (∀ n, q n ∈ Θ0) ∧
      (∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x))) ∧
      Filter.Tendsto (fun n => e (q n)) Filter.atTop (nhds (e p))) : Θ0.Nonempty := by
  obtain ⟨p0, hp0⟩ := hΘ
  obtain ⟨q, hq, -, -⟩ := h3 p0 hp0
  exact ⟨q 0, hq 0⟩

lemma side_meas {X P : Type*} [MeasurableSpace X] (D : Measure X)
    (m : ℕ) (hm : 0 < m) (Θ : Set P) (hΘ : Θ.Nonempty)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (hℓb : ∀ p s x, ℓ p s x ∈ Set.Icc (0 : ℝ) 1)
    (hℓm : ∀ p s, Measurable (ℓ p s))
    (Θ0 : Set P) (hΘ0 : Θ0.Countable) (hΘ0s : Θ0 ⊆ Θ)
    (h3 : ∀ p ∈ Θ, ∃ q : ℕ → P, (∀ n, q n ∈ Θ0) ∧
      (∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x))) ∧
      Filter.Tendsto (fun n => e (q n)) Filter.atTop (nhds (e p)))
    (sd : Fin m → Fin m ⊕ Fin m) (σ : Fin m → Bool) :
    Measurable (fun S : Fin m → X => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' Θ)) := by
  have hsgn : ∀ (b : Bool) (y : ℝ), |(if b then (1 : ℝ) else -1) * y| = |y| := fun b y => by
    cases b <;> simp
  have habsℓ : ∀ p s x, |ℓ p s x| ≤ 1 := fun p s x => by
    have := hℓb p s x; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  let F : P → (Fin m → X) → ℝ := fun p S => (1 / (m : ℝ)) *
      ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)
  have hFm : ∀ p, Measurable (F p) := by
    intro p
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    exact ((hℓm p (sd i)).comp (measurable_pi_apply i)).const_mul _
  have hFb : ∀ p ∈ Θ, ∀ S, F p S ≤ 1 := fun p _ S =>
    (le_abs_self _).trans (abs_avg_le hm _ 1 fun i => by rw [hsgn]; exact habsℓ _ _ _)
  have happ : ∀ p ∈ Θ, ∀ S, ∀ ε > 0, ∃ q ∈ Θ0, F p S ≤ F q S + ε := by
    intro p hp S ε hε
    obtain ⟨q, hq, hql, -⟩ := approx_at Θ Θ0 ℓ e h3 p hp (fun i : Fin m => (sd i, S i)) ε hε
    refine ⟨q, hq, avg_le_avg_add hm _ _ ε fun i => ?_⟩
    rw [← mul_sub, hsgn, abs_sub_comm]
    exact hql i
  exact sup_meas Θ Θ0 hΘ0 hΘ0s hΘ F (fun p _ => hFm p) 1 hFb (Θ0_ne Θ Θ0 hΘ ℓ e h3) happ

lemma exp_bound {X P : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (m : ℕ) (hm : 0 < m) (Θ : Set P) (hΘ : Θ.Nonempty)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (hℓb : ∀ p s x, ℓ p s x ∈ Set.Icc (0 : ℝ) 1)
    (hℓm : ∀ p s, Measurable (ℓ p s))
    (h1 : ∀ p ∈ Θ, ∃ q ∈ Θ, (∀ i, ℓ q (Sum.inl i) = ℓ p (Sum.inl i)) ∧
      ∀ i, e p ≤ ∫ x, ℓ q (Sum.inr i) x ∂D)
    (h2 : ∀ τ : Fin m → Bool, ∀ p ∈ Θ, ∃ q ∈ Θ, ∀ i,
      ℓ q (Sum.inl i) = ℓ p (if τ i then Sum.inl i else Sum.inr i) ∧
      ℓ q (Sum.inr i) = ℓ p (if τ i then Sum.inr i else Sum.inl i))
    (Θ0 : Set P) (hΘ0 : Θ0.Countable) (hΘ0s : Θ0 ⊆ Θ)
    (h3 : ∀ p ∈ Θ, ∃ q : ℕ → P, (∀ n, q n ∈ Θ0) ∧
      (∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x))) ∧
      Filter.Tendsto (fun n => e (q n)) Filter.atTop (nhds (e p)))
    (B : ℝ)
    (hBl : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (hBr : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (hdevint : Integrable (fun S : Fin m → X =>
        sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ))
        (Measure.pi (fun _ : Fin m => D))) :
    ∫ S, sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)
      ∂(Measure.pi (fun _ : Fin m => D)) ≤ 2 * B := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set ν := μ.prod μ with hν
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have habsℓ : ∀ p s x, |ℓ p s x| ≤ 1 := fun p s x => by
    have := hℓb p s x; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hdiffℓ : ∀ p s s' x x', |ℓ p s x - ℓ p s' x'| ≤ 1 := fun p s s' x x' => by
    have ha := hℓb p s x; have hb := hℓb p s' x'
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hsgn : ∀ (b : Bool) (y : ℝ), |(if b then (1 : ℝ) else -1) * y| = |y| := fun b y => by
    cases b <;> simp
  have htabs : ∀ τ p Z, |termT ℓ τ p Z| ≤ 1 := fun τ p Z =>
    abs_avg_le hm _ 1 fun i => by rw [hsgn]; exact hdiffℓ _ _ _ _ _
  have htm : ∀ τ p, Measurable (termT ℓ τ p) := fun τ p =>
    (Finset.measurable_sum _ fun i _ =>
      (((hℓm p _).comp ((measurable_pi_apply i).comp measurable_snd)).sub
        ((hℓm p _).comp ((measurable_pi_apply i).comp measurable_fst))).const_mul _).const_mul _
  obtain ⟨p0, hp0⟩ := hΘ
  let JT : (Fin m → Bool) → (Fin m → X) × (Fin m → X) → ℝ := fun τ Z =>
    sSup ((fun p => termT ℓ τ p Z) '' Θ)
  have hJbdd : ∀ τ Z, BddAbove ((fun p => termT ℓ τ p Z) '' Θ) := fun τ Z =>
    bdd_of_le Θ _ 1 fun p _ => (le_abs_self _).trans (htabs τ p Z)
  have hJabs : ∀ τ Z, |JT τ Z| ≤ 1 := fun τ Z => by
    rw [abs_le]; constructor
    · exact le_trans (by linarith [(abs_le.1 (htabs τ p0 Z)).1]) (le_csSup (hJbdd τ Z) ⟨p0, hp0, rfl⟩)
    · exact csSup_le ⟨_, p0, hp0, rfl⟩ (by
        rintro _ ⟨p, hp, rfl⟩; exact (le_abs_self _).trans (htabs τ p Z))
  have hJm : ∀ τ, Measurable (JT τ) := fun τ => by
    refine sup_meas Θ Θ0 hΘ0 hΘ0s ⟨p0, hp0⟩ (termT ℓ τ) (fun p _ => htm τ p) 1
      (fun p _ Z => (le_abs_self _).trans (htabs τ p Z)) (Θ0_ne Θ Θ0 ⟨p0, hp0⟩ ℓ e h3) ?_
    intro p hp Z ε hε
    obtain ⟨q, hq, hql, -⟩ := approx_at Θ Θ0 ℓ e h3 p hp
      (Sum.elim (fun i : Fin m => ((Sum.inl i : Fin m ⊕ Fin m), Z.1 i))
        (fun i : Fin m => ((Sum.inr i : Fin m ⊕ Fin m), Z.2 i))) (ε / 2) (by positivity)
    refine ⟨q, hq, ?_⟩
    unfold termT
    have := avg_le_avg_add hm
      (fun i => (if τ i then (1 : ℝ) else -1) * (ℓ p (Sum.inr i) (Z.2 i) - ℓ p (Sum.inl i) (Z.1 i)))
      (fun i => (if τ i then (1 : ℝ) else -1) * (ℓ q (Sum.inr i) (Z.2 i) - ℓ q (Sum.inl i) (Z.1 i)))
      ε fun i => by
        rw [← mul_sub, hsgn]
        have a1 : |ℓ q (Sum.inr i) (Z.2 i) - ℓ p (Sum.inr i) (Z.2 i)| ≤ ε / 2 := hql (Sum.inr i)
        have a2 : |ℓ q (Sum.inl i) (Z.1 i) - ℓ p (Sum.inl i) (Z.1 i)| ≤ ε / 2 := hql (Sum.inl i)
        rw [abs_le] at a1 a2 ⊢
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    exact this
  have hJint : ∀ τ, Integrable (JT τ) ν := fun τ => int_of_bdd ν _ (hJm τ) 1 (hJabs τ)
  let J := JT (fun _ => true)
  -- Claim 1
  have hc1 : ∀ S, sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)
      ≤ ∫ S', J (S, S') ∂μ := by
    intro S
    apply csSup_le (Set.Nonempty.image _ ⟨p0, hp0⟩)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hql, hqe⟩ := h1 p hp
    have hsec : Integrable (fun S' => termT ℓ (fun _ => true) q (S, S')) μ :=
      int_of_bdd μ _ ((htm _ q).comp measurable_prodMk_left) 1 fun S' => htabs _ _ _
    have hsecJ : Integrable (fun S' => J (S, S')) μ :=
      int_of_bdd μ _ ((hJm _).comp measurable_prodMk_left) 1 fun S' => hJabs _ _
    have hval : ∫ S', termT ℓ (fun _ => true) q (S, S') ∂μ =
        (1 / (m : ℝ)) * ∑ i, ∫ x, ℓ q (Sum.inr i) x ∂D -
          (1 / (m : ℝ)) * ∑ i, ℓ q (Sum.inl i) (S i) := by
      have hint : ∀ i, Integrable (fun S' : Fin m → X => ℓ q (Sum.inr i) (S' i)) μ := fun i =>
        int_of_bdd μ _ ((hℓm _ _).comp (measurable_pi_apply i)) 1 fun _ => habsℓ _ _ _
      have : (fun S' => termT ℓ (fun _ => true) q (S, S')) = fun S' =>
          (1 / (m : ℝ)) * ∑ i, ℓ q (Sum.inr i) (S' i) -
            (1 / (m : ℝ)) * ∑ i, ℓ q (Sum.inl i) (S i) := by
        funext S'
        unfold termT
        simp only [if_true, one_mul]
        rw [Finset.sum_sub_distrib, mul_sub]
      rw [this, integral_sub, integral_const, integral_const_mul, integral_finsetSum]
      · simp only [probReal_univ, one_smul]
        congr 2
        apply Finset.sum_congr rfl
        intro i _
        exact integral_comp_eval (μ := fun _ : Fin m => D) (hℓm _ _).aestronglyMeasurable
      · exact fun i _ => hint i
      · exact (integrable_finsetSum _ fun i _ => hint i).const_mul _
      · exact integrable_const _
    have hep : e p ≤ (1 / (m : ℝ)) * ∑ i, ∫ x, ℓ q (Sum.inr i) x ∂D := by
      have : (1 / (m : ℝ)) * ∑ _i : Fin m, e p = e p := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [← this]
      gcongr with i
      exact hqe i
    have hlq : ∑ i, ℓ q (Sum.inl i) (S i) = ∑ i, ℓ p (Sum.inl i) (S i) := by
      simp only [hql]
    have hmono : ∫ S', termT ℓ (fun _ => true) q (S, S') ∂μ ≤ ∫ S', J (S, S') ∂μ :=
      integral_mono hsec hsecJ fun S' => le_csSup (hJbdd _ _) ⟨q, hq, rfl⟩
    show e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i) ≤ _
    rw [← hlq]
    linarith
  -- Claim 2
  have hc2 : ∫ S, sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ) ∂μ
      ≤ ∫ Z, J Z ∂ν := by
    rw [hν, integral_prod _ (hJint _)]
    exact integral_mono hdevint (hJint _).integral_prod_left hc1
  -- Claim 3
  have hc3 : ∀ τ, ∫ Z, J Z ∂ν = ∫ Z, JT τ Z ∂ν := by
    intro τ
    have hJs : ∀ Z, J (swapT τ Z) = JT τ Z := by
      intro Z
      show sSup _ = sSup _
      congr 1
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q, hq, hpq⟩ := h2 τ p hp
        exact ⟨q, hq, (termT_swap ℓ τ p q hpq Z).1⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q, hq, hpq⟩ := h2 τ p hp
        exact ⟨q, hq, (termT_swap ℓ τ p q hpq Z).2⟩
    have hmp := swapT_mp D τ
    calc ∫ Z, J Z ∂ν = ∫ Z, J Z ∂(Measure.map (swapT τ) ν) := by rw [hmp.map_eq]
      _ = ∫ Z, J (swapT τ Z) ∂ν :=
          integral_map hmp.measurable.aemeasurable (hJm _).aestronglyMeasurable
      _ = ∫ Z, JT τ Z ∂ν := by simp_rw [hJs]
  -- the empirical Rademacher averages of the two halves
  let Rs : (Fin m → Fin m ⊕ Fin m) → (Fin m → X) → ℝ := fun sd S =>
    (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' Θ)
  have hFabs : ∀ (sd : Fin m → Fin m ⊕ Fin m) (σ : Fin m → Bool) (S : Fin m → X) p,
      |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)| ≤ 1 :=
    fun sd σ S p => abs_avg_le hm _ 1 fun i => by rw [hsgn]; exact habsℓ _ _ _
  have hsupabs : ∀ (sd : Fin m → Fin m ⊕ Fin m) (σ : Fin m → Bool) (S : Fin m → X),
      |sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' Θ)| ≤ 1 := by
    intro sd σ S
    rw [abs_le]; constructor
    · exact le_trans (by linarith [(abs_le.1 (hFabs sd σ S p0)).1])
        (le_csSup (bdd_of_le Θ _ 1 fun p _ => (le_abs_self _).trans (hFabs sd σ S p))
          ⟨p0, hp0, rfl⟩)
    · exact csSup_le ⟨_, p0, hp0, rfl⟩ (by
        rintro _ ⟨p, hp, rfl⟩; exact (le_abs_self _).trans (hFabs sd σ S p))
  have hRabs : ∀ sd S, |Rs sd S| ≤ 1 := by
    intro sd S
    show |(1 / (2 : ℝ) ^ m) * _| ≤ 1
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ m)]
    calc 1 / (2 : ℝ) ^ m * |∑ σ : Fin m → Bool, _| ≤ 1 / (2 : ℝ) ^ m * ∑ _σ : Fin m → Bool, (1 : ℝ) := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hsupabs sd σ S)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp
  have hsm : ∀ (sd : Fin m → Fin m ⊕ Fin m) (σ : Fin m → Bool),
      Measurable (fun S : Fin m → X => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' Θ)) :=
    fun sd σ => side_meas D m hm Θ ⟨p0, hp0⟩ ℓ e hℓb hℓm Θ0 hΘ0 hΘ0s h3 sd σ
  have hRm : ∀ sd, Measurable (Rs sd) := fun sd =>
    (Finset.measurable_sum _ fun σ _ => hsm sd σ).const_mul _
  -- Claim 4
  have hc4 : ∀ Z, (1 / (2 : ℝ) ^ m) * ∑ τ : Fin m → Bool, JT τ Z ≤
      Rs Sum.inr Z.2 + Rs Sum.inl Z.1 := by
    intro Z
    let A : (Fin m → Bool) → ℝ := fun σ => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (Z.2 i)) '' Θ)
    let C : (Fin m → Bool) → ℝ := fun σ => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (Z.1 i)) '' Θ)
    have hle : ∀ τ, JT τ Z ≤ A τ + C (fun i => !τ i) := by
      intro τ
      have hsplit : ∀ p, termT ℓ τ p Z = (1 / (m : ℝ)) *
          ∑ i, (if τ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (Z.2 i) + (1 / (m : ℝ)) *
          ∑ i, (if (!τ i) then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (Z.1 i) := by
        intro p
        unfold termT
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        cases τ i <;> simp <;> ring
      have hfun : (fun p => termT ℓ τ p Z) = fun p => (fun p => (1 / (m : ℝ)) *
          ∑ i, (if τ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (Z.2 i)) p + (fun p => (1 / (m : ℝ)) *
          ∑ i, (if (!τ i) then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (Z.1 i)) p := by
        funext p; exact hsplit p
      show sSup _ ≤ _
      rw [hfun]
      refine sup_add_le Θ ⟨p0, hp0⟩ _ _ (bdd_of_le Θ _ 1 fun p _ => ?_) (bdd_of_le Θ _ 1 fun p _ => ?_)
      · exact (le_abs_self _).trans (abs_avg_le hm _ 1 fun i => by rw [hsgn]; exact habsℓ _ _ _)
      · exact (le_abs_self _).trans (abs_avg_le hm _ 1 fun i => by rw [hsgn]; exact habsℓ _ _ _)
    have hC : ∑ τ : Fin m → Bool, C (fun i => !τ i) = ∑ σ : Fin m → Bool, C σ :=
      Fintype.sum_bijective (fun τ i => !τ i)
        (Function.Involutive.bijective fun τ => funext fun i => Bool.not_not _) _ _ fun _ => rfl
    have hsum : ∑ τ, JT τ Z ≤ ∑ τ, A τ + ∑ σ, C σ := by
      rw [← hC, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun τ _ => hle τ
    have hpos : (0 : ℝ) < 1 / 2 ^ m := by positivity
    calc (1 / (2 : ℝ) ^ m) * ∑ τ, JT τ Z ≤ (1 / (2 : ℝ) ^ m) * (∑ τ, A τ + ∑ σ, C σ) := by gcongr
      _ = (1 / (2 : ℝ) ^ m) * ∑ τ, A τ + (1 / (2 : ℝ) ^ m) * ∑ σ, C σ := mul_add _ _ _
  -- combine
  have hcard : (∑ _τ : Fin m → Bool, (1 : ℝ)) = 2 ^ m := by simp
  have hJavg : ∫ Z, J Z ∂ν = ∫ Z, (1 / (2 : ℝ) ^ m) * ∑ τ : Fin m → Bool, JT τ Z ∂ν := by
    rw [integral_const_mul, integral_finsetSum _ fun τ _ => hJint τ]
    simp_rw [← hc3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hfin : ∫ Z, (1 / (2 : ℝ) ^ m) * ∑ τ : Fin m → Bool, JT τ Z ∂ν ≤ 2 * B := by
    have hi2 : Integrable (fun Z : (Fin m → X) × (Fin m → X) => Rs Sum.inr Z.2) ν :=
      int_of_bdd ν _ ((hRm _).comp measurable_snd) 1 fun Z => hRabs _ _
    have hi1 : Integrable (fun Z : (Fin m → X) × (Fin m → X) => Rs Sum.inl Z.1) ν :=
      int_of_bdd ν _ ((hRm _).comp measurable_fst) 1 fun Z => hRabs _ _
    calc ∫ Z, (1 / (2 : ℝ) ^ m) * ∑ τ : Fin m → Bool, JT τ Z ∂ν
        ≤ ∫ Z, (Rs Sum.inr Z.2 + Rs Sum.inl Z.1) ∂ν :=
          integral_mono ((integrable_finsetSum _ fun τ _ => hJint τ).const_mul _)
            (hi2.add hi1) hc4
      _ = ∫ Z, Rs Sum.inr Z.2 ∂ν + ∫ Z, Rs Sum.inl Z.1 ∂ν := integral_add hi2 hi1
      _ = ∫ S, Rs Sum.inr S ∂μ + ∫ S, Rs Sum.inl S ∂μ := by
          rw [hν, integral_fun_snd, integral_fun_fst]; simp
      _ ≤ B + B := add_le_add hBr hBl
      _ = 2 * B := by ring
  linarith

end AST3

open AST3 in
theorem solution {X P : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (m : ℕ) (hm : 0 < m) (Θ : Set P) (hΘ : Θ.Nonempty)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (hℓb : ∀ p s x, ℓ p s x ∈ Set.Icc (0 : ℝ) 1)
    (hℓm : ∀ p s, Measurable (ℓ p s))
    (h1 : ∀ p ∈ Θ, ∃ q ∈ Θ, (∀ i, ℓ q (Sum.inl i) = ℓ p (Sum.inl i)) ∧
      ∀ i, e p ≤ ∫ x, ℓ q (Sum.inr i) x ∂D)
    (h2 : ∀ τ : Fin m → Bool, ∀ p ∈ Θ, ∃ q ∈ Θ, ∀ i,
      ℓ q (Sum.inl i) = ℓ p (if τ i then Sum.inl i else Sum.inr i) ∧
      ℓ q (Sum.inr i) = ℓ p (if τ i then Sum.inr i else Sum.inl i))
    (Θ0 : Set P) (hΘ0 : Θ0.Countable) (hΘ0s : Θ0 ⊆ Θ)
    (h3 : ∀ p ∈ Θ, ∃ q : ℕ → P, (∀ n, q n ∈ Θ0) ∧
      (∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x))) ∧
      Filter.Tendsto (fun n => e (q n)) Filter.atTop (nhds (e p)))
    (B : ℝ)
    (hBl : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (hBr : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Measurable (fun S : Fin m → X =>
        sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)) ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)
        ≤ 2 * B + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  classical
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let i0 : Fin m := ⟨0, hm⟩
  have habsℓ : ∀ p s x, |ℓ p s x| ≤ 1 := fun p s x => by
    have := hℓb p s x; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hdiffℓ : ∀ p s s' x x', |ℓ p s x - ℓ p s' x'| ≤ 1 := fun p s s' x x' => by
    have ha := hℓb p s x; have hb := hℓb p s' x'
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hintℓ : ∀ p s, Integrable (ℓ p s) D := fun p s => int_of_bdd D _ (hℓm p s) 1 (habsℓ p s)
  have he1 : ∀ p ∈ Θ, e p ≤ 1 := by
    intro p hp
    obtain ⟨q, -, -, hq⟩ := h1 p hp
    refine (hq i0).trans ?_
    calc ∫ x, ℓ q (Sum.inr i0) x ∂D ≤ ∫ _x, (1 : ℝ) ∂D :=
          integral_mono (hintℓ _ _) (integrable_const _) (fun x => (hℓb _ _ x).2)
      _ = 1 := by simp
  -- the objective
  let obj : P → (Fin m → X) → ℝ := fun p S => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)
  let dev : (Fin m → X) → ℝ := fun S => sSup ((fun p => obj p S) '' Θ)
  have havg01 : ∀ p (S : Fin m → X), 0 ≤ (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i) ∧
      (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i) ≤ 1 := fun p S => by
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hℓb _ _ _).1), ?_⟩
    exact (le_abs_self _).trans (abs_avg_le hm _ 1 fun i => habsℓ _ _ _)
  have hobj1 : ∀ p ∈ Θ, ∀ S, obj p S ≤ 1 := fun p hp S => by
    have := he1 p hp; have := (havg01 p S).1; simp only [obj]; linarith
  have hobjm : ∀ p, Measurable (obj p) := fun p =>
    (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      (hℓm p _).comp (measurable_pi_apply i)) _).const_sub _
  have hdevm : Measurable dev := by
    refine sup_meas Θ Θ0 hΘ0 hΘ0s hΘ obj (fun p _ => hobjm p) 1 hobj1
      (Θ0_ne Θ Θ0 hΘ ℓ e h3) ?_
    intro p hp S ε hε
    obtain ⟨q, hq, hql, hqe⟩ := approx_at Θ Θ0 ℓ e h3 p hp
      (fun i : Fin m => ((Sum.inl i : Fin m ⊕ Fin m), S i)) (ε / 2) (by positivity)
    refine ⟨q, hq, ?_⟩
    have := avg_le_avg_add hm (fun i => ℓ q (Sum.inl i) (S i)) (fun i => ℓ p (Sum.inl i) (S i))
      (ε / 2) fun i => hql i
    have := (abs_le.1 hqe).1
    simp only [obj]; linarith
  have hdev_bdd : ∀ S, BddAbove ((fun p => obj p S) '' Θ) := fun S => bdd_of_le Θ _ 1 (hobj1 · · S)
  obtain ⟨p0, hp0⟩ := hΘ
  have hdev_lo : ∀ S, e p0 - 1 ≤ dev S := fun S => by
    have := (havg01 p0 S).2
    exact le_trans (by simp only [obj]; linarith) (le_csSup (hdev_bdd S) ⟨p0, hp0, rfl⟩)
  have hdev_hi : ∀ S, dev S ≤ 1 := fun S => csSup_le ⟨_, p0, hp0, rfl⟩ (by
    rintro _ ⟨p, hp, rfl⟩; exact hobj1 p hp S)
  have hdevint : Integrable dev μ := int_of_bdd μ dev hdevm (1 + |e p0 - 1|) fun S => by
    rw [abs_le]; constructor
    · linarith [hdev_lo S, neg_abs_le (e p0 - 1)]
    · linarith [hdev_hi S, abs_nonneg (e p0 - 1)]
  -- expectation bound
  have hE : ∫ S, dev S ∂μ ≤ 2 * B :=
    exp_bound D m hm Θ ⟨p0, hp0⟩ ℓ e hℓb hℓm h1 h2 Θ0 hΘ0 hΘ0s h3 B hBl hBr hdevint
  -- McDiarmid
  set t := Real.sqrt (Real.log (1 / δ) / (2 * m)) with ht
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hδ, hδ1⟩)
  have htpos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hbd : ∀ (S : Fin m → X) (i : Fin m) (z : X), |dev S - dev (Function.update S i z)| ≤ 1 / m := by
    intro S i z
    refine abs_sup_sub_sup_le Θ ⟨p0, hp0⟩ _ _ (hdev_bdd S) (hdev_bdd _) _ fun p hp => ?_
    have hs : ∑ j, ℓ p (Sum.inl j) (Function.update S i z j) - ∑ j, ℓ p (Sum.inl j) (S j)
        = ℓ p (Sum.inl i) z - ℓ p (Sum.inl i) (S i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Function.update_of_ne hj]
      · simp
    have : obj p S - obj p (Function.update S i z) =
        (1 / (m : ℝ)) * (ℓ p (Sum.inl i) z - ℓ p (Sum.inl i) (S i)) := by
      simp only [obj]; rw [← hs]; ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
    calc 1 / (m : ℝ) * |ℓ p (Sum.inl i) z - ℓ p (Sum.inl i) (S i)| ≤ 1 / m * 1 := by
          gcongr; exact hdiffℓ _ _ _ _ _
      _ = 1 / m := mul_one _
  have hmc := RadGauss.RiskBound.mcdiarmid_inequality m (fun _ => D) dev hdevm (fun _ => 1 / (m : ℝ))
    (fun i S z => hbd S i z) t htpos
  have hexp : Real.exp (-2 * t ^ 2 / ∑ _i : Fin m, (1 / (m : ℝ)) ^ 2) = δ := by
    rw [ht, Real.sq_sqrt (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show -2 * (Real.log (1 / δ) / (2 * m)) / (m * (1 / (m:ℝ)) ^ 2) = - Real.log (1 / δ) by
      field_simp]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  rw [hexp] at hmc
  refine ⟨hdevm, ?_⟩
  set G := {S : Fin m → X | dev S ≤ 2 * B + t} with hG
  have hGm : MeasurableSet G := measurableSet_le hdevm measurable_const
  have hGc : Gᶜ ⊆ {x | t ≤ dev x - ∫ y, dev y ∂μ} := by
    intro S hS
    simp only [hG, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS
    simp only [Set.mem_setOf_eq]; linarith
  have h1' : μ Gᶜ ≤ ENNReal.ofReal δ := (measure_mono hGc).trans hmc
  have hsum : μ G + μ Gᶜ = 1 := by rw [measure_add_measure_compl hGm, measure_univ]
  have hreal : (μ G).toReal + (μ Gᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]; simp
  have : (μ Gᶜ).toReal ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le h1'
  show 1 - δ ≤ (μ G).toReal
  linarith
