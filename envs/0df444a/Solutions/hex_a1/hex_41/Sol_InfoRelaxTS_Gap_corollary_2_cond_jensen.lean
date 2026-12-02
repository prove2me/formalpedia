-- Prove2me | solution 1 for InfoRelaxTS.Gap.corollary_2_cond_jensen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:21:47.500619+00:00
-- url     : https://prove2.me/submissions/75ea6a00-78dd-4c59-8a0d-93bdb79feae6

import Mathlib

open MeasureTheory

namespace InfoRelaxTS.Gap.C1

theorem pointwise (φ : ℝ → ℝ) (hφ : Monotone φ) (μ x : ℝ) :
    max (μ + φ x) 0 + (x - μ) * (if 0 ≤ μ + φ μ then 1 else 0) ≤ max (x + φ x) 0 := by
  split_ifs with h
  · rw [mul_one]
    rcases le_total μ x with hx | hx
    · have := hφ hx
      rw [max_eq_left (by linarith)]
      exact le_trans (by linarith) (le_max_left _ _)
    · rcases le_total 0 (μ + φ x) with h2 | h2
      · rw [max_eq_left h2]; exact le_trans (by linarith) (le_max_left _ _)
      · rw [max_eq_right h2]; exact le_trans (by linarith) (le_max_right _ _)
  · rw [mul_zero, add_zero]
    rcases le_total μ x with hx | hx
    · exact max_le_max (by linarith) le_rfl
    · have := hφ hx
      rw [max_eq_right (by push Not at h; linarith)]
      exact le_max_right _ _

theorem main {Ω : Type} (H : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (hH : H ≤ m0)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (φ : ℝ → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun x => φ x ω))
    (hmeas : Measurable[@Prod.instMeasurableSpace ℝ Ω _ H] (fun p : ℝ × Ω => φ p.1 p.2))
    (hX : Integrable X P) (hint : Integrable (fun ω => max (X ω + φ (X ω) ω) 0) P) :
    ∫ ω, max ((P[X|H]) ω + φ (X ω) ω) 0 ∂P ≤ ∫ ω, max (X ω + φ (X ω) ω) 0 ∂P := by
  set μ := P[X|H] with hμ
  have hμm : StronglyMeasurable[H] μ := stronglyMeasurable_condExp
  have hμi : Integrable μ P := integrable_condExp
  have hprod : @Prod.instMeasurableSpace ℝ Ω _ H ≤ @Prod.instMeasurableSpace ℝ Ω _ m0 :=
    sup_le_sup_left (MeasurableSpace.comap_mono hH) _
  have hφ0 : Measurable (fun p : ℝ × Ω => φ p.1 p.2) :=
    Measurable.mono hmeas hprod le_rfl
  have hcomp : AEMeasurable (fun ω => φ (X ω) ω) P :=
    hφ0.comp_aemeasurable (hX.aemeasurable.prodMk aemeasurable_id')
  have hint2 : Integrable (fun ω => max (μ ω + φ (X ω) ω) 0) P := by
    have hmeas2 : AEStronglyMeasurable (fun ω => max (μ ω + φ (X ω) ω) 0) P :=
      ((hμm.mono hH).measurable.aemeasurable.add hcomp).max aemeasurable_const
        |>.aestronglyMeasurable
    refine Integrable.mono' (hint.add (hX.sub hμi).abs) hmeas2
      (Filter.Eventually.of_forall fun ω => ?_)
    have h0 : 0 ≤ max (μ ω + φ (X ω) ω) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total 0 (μ ω + φ (X ω) ω) with h | h
    · rw [max_eq_left h]
      have := le_abs_self (μ ω - X ω)
      rw [abs_sub_comm] at this
      have h4 := le_max_left (X ω + φ (X ω) ω) 0
      linarith
    · rw [max_eq_right h]; positivity
  set s : Set Ω := {ω | 0 ≤ μ ω + φ (μ ω) ω} with hs
  have hsH : MeasurableSet[H] s := by
    have h1 : @Measurable Ω (ℝ × Ω) H (@Prod.instMeasurableSpace ℝ Ω _ H) (fun ω => (μ ω, ω)) :=
      @Measurable.prodMk Ω H ℝ Ω _ H μ (fun ω => ω) hμm.measurable (@measurable_id Ω H)
    have h1' : @Measurable Ω ℝ H _ (fun ω => φ (μ ω) ω) :=
      @Measurable.comp Ω (ℝ × Ω) ℝ H (@Prod.instMeasurableSpace ℝ Ω _ H) _ _ _ hmeas h1
    have h2 : Measurable[H] (fun ω => μ ω + φ (μ ω) ω) :=
      Measurable.add (m := H) hμm.measurable h1'
    exact measurableSet_le (mδ := H) (@measurable_const ℝ Ω _ H 0) h2
  set I : Ω → ℝ := s.indicator (fun _ => 1) with hI
  have hIval : ∀ ω, I ω = if 0 ≤ μ ω + φ (μ ω) ω then 1 else 0 := by
    intro ω; simp only [hI, Set.indicator, hs, Set.mem_setOf_eq]
  have hlin : Integrable (fun ω => (X ω - μ ω) * I ω) P := by
    have : (fun ω => (X ω - μ ω) * I ω) = s.indicator (fun ω => X ω - μ ω) := by
      funext ω; simp only [hI, Set.indicator]; split_ifs <;> simp
    rw [this]
    exact (hX.sub hμi).indicator (hH _ hsH)
  have hzero : ∫ ω, (X ω - μ ω) * I ω ∂P = 0 := by
    have : (fun ω => (X ω - μ ω) * I ω) = s.indicator (fun ω => X ω - μ ω) := by
      funext ω; simp only [hI, Set.indicator]; split_ifs <;> simp
    rw [this, integral_indicator (hH _ hsH), integral_sub hX.integrableOn hμi.integrableOn,
      setIntegral_condExp hH hX hsH, sub_self]
  calc ∫ ω, max (μ ω + φ (X ω) ω) 0 ∂P
      = ∫ ω, (max (μ ω + φ (X ω) ω) 0 + (X ω - μ ω) * I ω) ∂P := by
        rw [integral_add hint2 hlin, hzero, add_zero]
    _ ≤ ∫ ω, max (X ω + φ (X ω) ω) 0 ∂P := by
        refine integral_mono (hint2.add hlin) hint fun ω => ?_
        have := pointwise (fun x => φ x ω) (hmono ω) (μ ω) (X ω)
        rw [hIval ω]
        exact this

end InfoRelaxTS.Gap.C1

open MeasureTheory

namespace InfoRelaxTS.Gap.C2

theorem sup'_split (f : ℕ → ℝ) (n T : ℕ) (hnT : n < T) :
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one f =
      max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f)
        ((Finset.Ioc n T).sup' (Finset.nonempty_Ioc.mpr hnT) f) := by
  have hU : Finset.range (T + 1) = Finset.range (n + 1) ∪ Finset.Ioc n T := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  rw [← Finset.sup'_union Finset.nonempty_range_add_one (Finset.nonempty_Ioc.mpr hnT) f]
  exact Finset.sup'_congr _ hU (fun _ _ => rfl)

theorem sup'_const_add {s : Finset ℕ} (hs : s.Nonempty) (c : ℝ) (g : ℕ → ℝ) :
    s.sup' hs (fun i => c + g i) = c + s.sup' hs g := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi => by
      have := Finset.le_sup' g hi; linarith
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hs g
    rw [hjeq]
    exact Finset.le_sup' (fun i => c + g i) hj

theorem integrable_sup' {Ω : Type} {m0 : MeasurableSpace Ω} {P : Measure Ω} {s : Finset ℕ}
    (hs : s.Nonempty) (f : ℕ → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => s.sup' hs (fun i => f i ω)) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (by simp)
  | cons a s ha hs ih =>
    have e : (fun ω => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i => f i ω)) =
        fun ω => f a ω ⊔ s.sup' hs (fun i => f i ω) := by
      funext ω; rw [Finset.sup'_cons hs]
    rw [e]
    exact (hf a (by simp)).sup (ih fun i hi => hf i (by simp [hi]))

theorem max_eq (a b : ℝ) : max a b = max (b - a) 0 + a := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem main {Ω : Type} (H : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (hH : H ≤ m0)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (C : ℕ → Ω → ℝ) (T n : ℕ)
    (hC : ∀ i, StronglyMeasurable[H] (C i)) (hCi : ∀ i, Integrable (C i) P)
    (hX : Integrable X P) :
    ∫ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => (if n < i then (P[X|H]) ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω) ∂P ≤
      ∫ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => ((i - n : ℕ) : ℝ) * X ω + C i ω) ∂P := by
  rcases lt_or_ge n T with hnT | hnT
  · set μ := P[X|H] with hμ
    have hμi : Integrable μ P := integrable_condExp
    -- the H-measurable "max over the first n+1 indices"
    set A : Ω → ℝ := fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i => C i ω) with hA
    set B : ℝ → Ω → ℝ := fun x ω => (Finset.Ioc n T).sup' (Finset.nonempty_Ioc.mpr hnT)
      (fun i => ((i - n - 1 : ℕ) : ℝ) * x + C i ω) with hB
    set φ : ℝ → Ω → ℝ := fun x ω => B x ω - A ω with hφ
    have hLHS : ∀ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => ((i - n : ℕ) : ℝ) * X ω + C i ω) = max (X ω + φ (X ω) ω) 0 + A ω := by
      intro ω
      have e1 : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i => ((i - n : ℕ) : ℝ) * X ω + C i ω) = A ω := by
        refine Finset.sup'_congr _ rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [show i - n = 0 by omega]; simp
      have e2 : (Finset.Ioc n T).sup' (Finset.nonempty_Ioc.mpr hnT)
          (fun i => ((i - n : ℕ) : ℝ) * X ω + C i ω) = X ω + B (X ω) ω := by
        rw [hB]; simp only
        rw [← sup'_const_add]
        refine Finset.sup'_congr _ rfl fun i hi => ?_
        rw [Finset.mem_Ioc] at hi
        rw [show i - n = (i - n - 1) + 1 by omega]
        push_cast; ring
      rw [sup'_split _ n T hnT, e1, e2, max_eq]
      congr 2; simp only [hφ]; ring
    have hRHS : ∀ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => (if n < i then μ ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω) =
          max (μ ω + φ (X ω) ω) 0 + A ω := by
      intro ω
      have e1 : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i => (if n < i then μ ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω) = A ω := by
        refine Finset.sup'_congr _ rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega), show i - n - 1 = 0 by omega]; simp
      have e2 : (Finset.Ioc n T).sup' (Finset.nonempty_Ioc.mpr hnT)
          (fun i => (if n < i then μ ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω) =
            μ ω + B (X ω) ω := by
        rw [hB]; simp only
        rw [← sup'_const_add]
        refine Finset.sup'_congr _ rfl fun i hi => ?_
        rw [Finset.mem_Ioc] at hi
        rw [if_pos hi.1]; ring
      rw [sup'_split _ n T hnT, e1, e2, max_eq]
      congr 2; simp only [hφ]; ring
    have hmono : ∀ ω, Monotone (fun x => φ x ω) := by
      intro ω x x' hxx'
      simp only [hφ, hB]
      refine sub_le_sub_right (Finset.sup'_le _ _ fun i hi => ?_) _
      have hc : (0 : ℝ) ≤ ((i - n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact le_trans (by nlinarith) (Finset.le_sup' (fun i => ((i - n - 1 : ℕ) : ℝ) * x' + C i ω) hi)
    have hmeas : Measurable[@Prod.instMeasurableSpace ℝ Ω _ H] (fun p : ℝ × Ω => φ p.1 p.2) := by
      let _ : MeasurableSpace Ω := H
      have hCm : ∀ i, Measurable (C i) := fun i => (hC i).measurable
      refine Measurable.sub ?_ ?_
      · have e : (fun p : ℝ × Ω => B p.1 p.2) = (Finset.Ioc n T).sup' (Finset.nonempty_Ioc.mpr hnT)
            (fun i => fun p : ℝ × Ω => ((i - n - 1 : ℕ) : ℝ) * p.1 + C i p.2) := by
          funext p; rw [Finset.sup'_apply]
        rw [e]
        exact Finset.measurable_sup' _ fun i _ =>
          (measurable_const.mul measurable_fst).add ((hCm i).comp measurable_snd)
      · have e : (fun p : ℝ × Ω => A p.2) = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun i => fun p : ℝ × Ω => C i p.2) := by
          funext p; rw [Finset.sup'_apply]
        rw [e]
        exact Finset.measurable_sup' _ fun i _ => (hCm i).comp measurable_snd
    have hAi : Integrable A P := integrable_sup' _ _ fun i _ => hCi i
    have hLi : Integrable (fun ω => (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => ((i - n : ℕ) : ℝ) * X ω + C i ω)) P :=
      integrable_sup' _ (fun i ω => ((i - n : ℕ) : ℝ) * X ω + C i ω)
        fun i _ => (hX.const_mul _).add (hCi i)
    have hRi : Integrable (fun ω => (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => (if n < i then μ ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω)) P := by
      refine integrable_sup' _ (fun i ω => (if n < i then μ ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω)
        fun i _ => ?_
      refine Integrable.add (Integrable.add ?_ (hX.const_mul _)) (hCi i)
      split_ifs
      · exact hμi
      · exact integrable_const 0
    have hint : Integrable (fun ω => max (X ω + φ (X ω) ω) 0) P := by
      have := hLi.sub hAi
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply]; rw [hLHS ω]; ring
    have hint2 : Integrable (fun ω => max (μ ω + φ (X ω) ω) 0) P := by
      have := hRi.sub hAi
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply]; rw [hRHS ω]; ring
    have key := InfoRelaxTS.Gap.C1.main H hH P X φ hmono hmeas hX hint
    simp_rw [hLHS, hRHS]
    rw [integral_add hint2 hAi, integral_add hint hAi]
    linarith
  · -- n ≥ T: the two integrands coincide
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
    refine Finset.sup'_congr _ rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega), show i - n - 1 = 0 by omega, show i - n = 0 by omega]
    simp

end InfoRelaxTS.Gap.C2

theorem solution {Ω : Type} (H : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (hH : H ≤ m0)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (C : ℕ → Ω → ℝ) (T n : ℕ)
    (hC : ∀ i, StronglyMeasurable[H] (C i)) (hCi : ∀ i, Integrable (C i) P)
    (hX : Integrable X P) :
    ∫ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => (if n < i then (P[X|H]) ω else 0) + ((i - n - 1 : ℕ) : ℝ) * X ω + C i ω) ∂P ≤
      ∫ ω, (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun i => ((i - n : ℕ) : ℝ) * X ω + C i ω) ∂P :=
  InfoRelaxTS.Gap.C2.main H hH P X C T n hC hCi hX
