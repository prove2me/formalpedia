-- Prove2me | solution 1 for FoundationsML.ModelSelection.binary_uniform_deviation_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:24:15.24793+00:00
-- url     : https://prove2.me/submissions/a10a14f7-bbe8-4592-9e0b-592a0173c6c3

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_33.hex_20.Thm_RadGauss_RiskBound_mcdiarmid_inequality

open MeasureTheory

namespace FoundationsML.ModelSelection.UDMAux

noncomputable def emp {X P : Type*} {m : ℕ} (ℓ : P → X → ℝ) (p : P) (S : Fin m → X) : ℝ :=
  (1 / (m : ℝ)) * ∑ i, ℓ p (S i)

noncomputable def radS {X P : Type*} {m : ℕ} (Θ : Set P) (ℓ : P → X → ℝ) (σ : Fin m → Bool)
    (S : Fin m → X) : ℝ :=
  sSup ((fun p => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (S i)) '' Θ)

noncomputable def swapσ {X : Type*} {m : ℕ} (σ : Fin m → Bool)
    (q : (Fin m → X) × (Fin m → X)) : (Fin m → X) × (Fin m → X) :=
  (fun i => if σ i then q.1 i else q.2 i, fun i => if σ i then q.2 i else q.1 i)

lemma swapσ_mp {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {m : ℕ} (σ : Fin m → Bool) :
    MeasurePreserving (swapσ σ)
      ((Measure.pi fun _ : Fin m => D).prod (Measure.pi fun _ : Fin m => D))
      ((Measure.pi fun _ : Fin m => D).prod (Measure.pi fun _ : Fin m => D)) := by
  have hT := measurePreserving_arrowProdEquivProdArrow X X (Fin m) (fun _ => D) (fun _ => D)
  let f : Fin m → X × X → X × X := fun i z => if σ i then z else z.swap
  have hf : ∀ i, MeasurePreserving (f i) (D.prod D) (D.prod D) := by
    intro i
    by_cases h : σ i
    · simp only [f, h, if_true]; exact MeasurePreserving.id _
    · simp only [f, h]; exact Measure.measurePreserving_swap
  have hP := measurePreserving_pi (fun _ : Fin m => D.prod D) (fun _ => D.prod D) hf
  have hcomp := (hT.comp hP).comp hT.symm
  convert hcomp using 1
  funext q
  simp only [Function.comp_apply, swapσ]
  ext i <;> simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow, f] <;>
    split_ifs <;> rfl


lemma sSup_mem_Icc' {s : Set ℝ} (hs : s.Nonempty) {a b : ℝ} (h : ∀ y ∈ s, y ∈ Set.Icc a b) :
    sSup s ∈ Set.Icc a b := by
  obtain ⟨y0, hy0⟩ := hs
  have hbdd : BddAbove s := ⟨b, fun y hy => (h y hy).2⟩
  exact ⟨(h y0 hy0).1.trans (le_csSup hbdd hy0), csSup_le ⟨y0, hy0⟩ (fun y hy => (h y hy).2)⟩

lemma integrable_of_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {a b : ℝ} (h : ∀ x, f x ∈ Set.Icc a b) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable (max |a| |b|) (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_le]
  have := h x
  constructor
  · have : -max |a| |b| ≤ a := by
      have := le_max_left |a| |b|; have := neg_abs_le a; linarith
    linarith [(h x).1]
  · have : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
    linarith [(h x).2]

lemma emp_mem {X P : Type*} {m : ℕ} (ℓ : P → X → ℝ) (hℓb : ∀ p x, ℓ p x ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 < m) (p : P) (S : Fin m → X) : emp ℓ p S ∈ Set.Icc (0:ℝ) 1 := by
  unfold emp
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => (hℓb p (S i)).1))
  · have : ∑ i, ℓ p (S i) ≤ ∑ _i : Fin m, (1:ℝ) := Finset.sum_le_sum (fun i _ => (hℓb p (S i)).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [one_div_mul_eq_div, div_le_one hm']; exact this

lemma signed_mem {X P : Type*} {m : ℕ} (ℓ : P → X → ℝ) (hℓb : ∀ p x, ℓ p x ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 < m) (σ : Fin m → Bool) (p : P) (S : Fin m → X) :
    (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (S i) ∈ Set.Icc (-1:ℝ) 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb : ∀ i, |(if σ i then (1 : ℝ) else -1) * ℓ p (S i)| ≤ 1 := by
    intro i; rw [abs_mul]
    have h1 : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [h1, one_mul, abs_of_nonneg (hℓb p (S i)).1]; exact (hℓb p (S i)).2
  have hs : |∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (S i)| ≤ m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    simpa using this
  rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  rw [one_div_mul_eq_div, div_le_one hm']; exact hs

lemma sum_neg_bool {m : ℕ} (F : (Fin m → Bool) → ℝ) :
    ∑ σ : Fin m → Bool, F (fun i => !σ i) = ∑ σ, F σ := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  exact Fintype.sum_equiv (hinv.toPerm _) _ _ (fun σ => rfl)

lemma sym_bound {X P : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (m : ℕ) (hm : 0 < m) (Θ : Set P) (hΘ : Θ.Nonempty) (ℓ : P → X → ℝ)
    (hℓb : ∀ p x, ℓ p x ∈ Set.Icc (0:ℝ) 1) (hℓm : ∀ p, Measurable (ℓ p))
    (hdev : Measurable (fun S : Fin m → X =>
      sSup ((fun p => (∫ x, ℓ p x ∂D) - emp ℓ p S) '' Θ)))
    (hghost : Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun p => emp ℓ p q.2 - emp ℓ p q.1) '' Θ)))
    (hrad : Measurable (fun S : Fin m → X => (1 / (2:ℝ) ^ m) * ∑ σ, radS Θ ℓ σ S)) :
    ∫ S, sSup ((fun p => (∫ x, ℓ p x ∂D) - emp ℓ p S) '' Θ) ∂(Measure.pi fun _ : Fin m => D) ≤
      2 * ∫ S, (1 / (2:ℝ) ^ m) * ∑ σ, radS Θ ℓ σ S ∂(Measure.pi fun _ : Fin m => D) := by
  set μ := Measure.pi fun _ : Fin m => D with hμ
  set Φ := fun S : Fin m → X => sSup ((fun p => (∫ x, ℓ p x ∂D) - emp ℓ p S) '' Θ) with hΦ
  set Ψ := fun q : (Fin m → X) × (Fin m → X) => sSup ((fun p => emp ℓ p q.2 - emp ℓ p q.1) '' Θ)
    with hΨ
  set Rb := fun S : Fin m → X => (1 / (2:ℝ) ^ m) * ∑ σ, radS Θ ℓ σ S with hRb
  have hint_mem : ∀ p, (∫ x, ℓ p x ∂D) ∈ Set.Icc (0:ℝ) 1 := by
    intro p
    constructor
    · exact integral_nonneg (fun x => (hℓb p x).1)
    · calc (∫ x, ℓ p x ∂D) ≤ ∫ _x, (1:ℝ) ∂D :=
            integral_mono (integrable_of_Icc D (hℓm p) (hℓb p)) (integrable_const _)
              (fun x => (hℓb p x).2)
        _ = 1 := by simp
  have hΦmem : ∀ S, Φ S ∈ Set.Icc (-1:ℝ) 1 := by
    intro S; apply sSup_mem_Icc' (hΘ.image _)
    rintro y ⟨p, -, rfl⟩
    have := hint_mem p; have := emp_mem ℓ hℓb hm p S
    constructor <;> simp only [Set.mem_Icc] at * <;> linarith
  have hΨmem : ∀ q, Ψ q ∈ Set.Icc (-1:ℝ) 1 := by
    intro q; apply sSup_mem_Icc' (hΘ.image _)
    rintro y ⟨p, -, rfl⟩
    have := emp_mem ℓ hℓb hm p q.1; have := emp_mem ℓ hℓb hm p q.2
    constructor <;> simp only [Set.mem_Icc] at * <;> linarith
  have hradmem : ∀ (σ : Fin m → Bool) (S : Fin m → X), radS Θ ℓ σ S ∈ Set.Icc (-1:ℝ) 1 := by
    intro σ S; apply sSup_mem_Icc' (hΘ.image _)
    rintro y ⟨p, -, rfl⟩; exact signed_mem ℓ hℓb hm σ p S
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  have hRbmem : ∀ S, Rb S ∈ Set.Icc (-1:ℝ) 1 := by
    intro S
    have h1 : ∑ σ, radS Θ ℓ σ S ≤ ∑ _σ : Fin m → Bool, (1:ℝ) :=
      Finset.sum_le_sum (fun σ _ => (hradmem σ S).2)
    have h2 : ∑ _σ : Fin m → Bool, (-1:ℝ) ≤ ∑ σ, radS Θ ℓ σ S :=
      Finset.sum_le_sum (fun σ _ => (hradmem σ S).1)
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, mul_neg] at h1 h2
    have hp : (0:ℝ) < 2 ^ m := by positivity
    simp only [hRb, Set.mem_Icc]
    constructor
    · rw [one_div_mul_eq_div, le_div_iff₀ hp]; push_cast at h2 ⊢; linarith
    · rw [one_div_mul_eq_div, div_le_one hp]; push_cast at h1 ⊢; linarith
  have hΨbdd : ∀ q : (Fin m → X) × (Fin m → X),
      BddAbove ((fun p => emp ℓ p q.2 - emp ℓ p q.1) '' Θ) := by
    intro q; refine ⟨1, ?_⟩
    rintro y ⟨p, -, rfl⟩
    have := emp_mem ℓ hℓb hm p q.1; have := emp_mem ℓ hℓb hm p q.2
    simp only [Set.mem_Icc] at *; linarith
  set μ2 := μ.prod μ with hμ2
  have hΨint : Integrable Ψ μ2 := integrable_of_Icc μ2 hghost hΨmem
  have hempint : ∀ p, ∫ S', emp ℓ p S' ∂μ = ∫ x, ℓ p x ∂D := by
    intro p
    unfold emp
    rw [integral_const_mul, integral_finset_sum]
    · simp_rw [hμ, integral_comp_eval (μ := fun _ : Fin m => D) (hℓm p).aestronglyMeasurable]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    · intro i _
      exact integrable_of_Icc μ ((hℓm p).comp (measurable_pi_apply i)) (fun S => hℓb p (S i))
  -- step 1
  have step1 : ∀ S, Φ S ≤ ∫ S', Ψ (S, S') ∂μ := by
    intro S
    apply csSup_le (hΘ.image _)
    rintro y ⟨p, hp, rfl⟩
    have hsec : Integrable (fun S' => Ψ (S, S')) μ :=
      integrable_of_Icc μ (hghost.comp measurable_prodMk_left) (fun S' => hΨmem _)
    have heq : (∫ x, ℓ p x ∂D) - emp ℓ p S = ∫ S', (emp ℓ p S' - emp ℓ p S) ∂μ := by
      rw [integral_sub, hempint, integral_const]; · simp
      · exact integrable_of_Icc μ (by unfold emp; fun_prop) (fun S' => emp_mem ℓ hℓb hm p S')
      · exact integrable_const _
    show (∫ x, ℓ p x ∂D) - emp ℓ p S ≤ _
    rw [heq]
    apply integral_mono _ hsec
    · intro S'
      apply le_csSup (hΨbdd (S, S'))
      exact ⟨p, hp, rfl⟩
    · exact integrable_of_Icc μ (a := -1) (b := 1) (by unfold emp; fun_prop) (fun S' => by
        have := emp_mem ℓ hℓb hm p S'; have := emp_mem ℓ hℓb hm p S
        constructor <;> simp only [Set.mem_Icc] at * <;> linarith)
  -- step 2
  have step2 : ∫ S, Φ S ∂μ ≤ ∫ q, Ψ q ∂μ2 := by
    rw [hμ2, integral_prod Ψ hΨint]
    apply integral_mono (integrable_of_Icc μ hdev hΦmem) hΨint.integral_prod_left step1
  -- step 3: swap invariance
  have hsw : ∀ σ : Fin m → Bool, ∫ q, Ψ q ∂μ2 = ∫ q, Ψ (swapσ σ q) ∂μ2 := by
    intro σ
    have hmp := swapσ_mp D σ
    have := integral_map (μ := μ2) (φ := swapσ σ) hmp.measurable.aemeasurable
      (f := Ψ) (by rw [hmp.map_eq]; exact hghost.aestronglyMeasurable)
    rw [hmp.map_eq] at this
    exact this
  have hswint : ∀ σ : Fin m → Bool, Integrable (fun q => Ψ (swapσ σ q)) μ2 := fun σ =>
    integrable_of_Icc μ2 (hghost.comp (swapσ_mp D σ).measurable) (fun q => hΨmem _)
  have step4 : ∫ q, Ψ q ∂μ2 = ∫ q, (1 / (2:ℝ) ^ m) * ∑ σ, Ψ (swapσ σ q) ∂μ2 := by
    rw [integral_const_mul, integral_finset_sum _ (fun σ _ => hswint σ)]
    simp_rw [← hsw]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast
    field_simp
  -- step 5: pointwise bound
  have step5 : ∀ q : (Fin m → X) × (Fin m → X), (1 / (2:ℝ) ^ m) * ∑ σ, Ψ (swapσ σ q) ≤
      Rb q.2 + Rb q.1 := by
    intro q
    have hpt : ∀ σ : Fin m → Bool,
        Ψ (swapσ σ q) ≤ radS Θ ℓ σ q.2 + radS Θ ℓ (fun i => !σ i) q.1 := by
      intro σ
      apply csSup_le (hΘ.image _)
      rintro y ⟨p, hp, rfl⟩
      have e1 : emp ℓ p (swapσ σ q).2 - emp ℓ p (swapσ σ q).1 =
          (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (q.2 i) +
          (1 / (m : ℝ)) * ∑ i, (if (!σ i) then (1 : ℝ) else -1) * ℓ p (q.1 i) := by
        unfold emp swapσ
        simp only
        rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h] <;> ring
      show emp ℓ p (swapσ σ q).2 - emp ℓ p (swapσ σ q).1 ≤ _
      rw [e1]
      have hb : ∀ (τ : Fin m → Bool) (T : Fin m → X), BddAbove ((fun p =>
          (1 / (m : ℝ)) * ∑ i, (if τ i then (1 : ℝ) else -1) * ℓ p (T i)) '' Θ) := by
        intro τ T; refine ⟨1, ?_⟩
        rintro y ⟨p', -, rfl⟩; exact (signed_mem ℓ hℓb hm τ p' T).2
      apply add_le_add
      · exact le_csSup (hb σ q.2) ⟨p, hp, rfl⟩
      · exact le_csSup (hb (fun i => !σ i) q.1) ⟨p, hp, rfl⟩
    calc (1 / (2:ℝ) ^ m) * ∑ σ, Ψ (swapσ σ q)
        ≤ (1 / (2:ℝ) ^ m) * ∑ σ, (radS Θ ℓ σ q.2 + radS Θ ℓ (fun i => !σ i) q.1) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hpt σ)) (by positivity)
      _ = Rb q.2 + Rb q.1 := by
          rw [Finset.sum_add_distrib, sum_neg_bool (fun τ => radS Θ ℓ τ q.1)]
          simp only [hRb]; ring
  -- step 6: integrate
  have hRbint : Integrable Rb μ := integrable_of_Icc μ hrad hRbmem
  calc ∫ S, Φ S ∂μ ≤ ∫ q, Ψ q ∂μ2 := step2
    _ = ∫ q, (1 / (2:ℝ) ^ m) * ∑ σ, Ψ (swapσ σ q) ∂μ2 := step4
    _ ≤ ∫ q, (Rb q.2 + Rb q.1) ∂μ2 := by
        apply integral_mono _ _ step5
        · exact (integrable_finset_sum _ (fun σ _ => hswint σ)).const_mul _
        · exact (integrable_of_Icc μ2 (a := -1) (b := 1) (hrad.comp measurable_snd)
            (fun q => hRbmem _)).add
            (integrable_of_Icc μ2 (a := -1) (b := 1) (hrad.comp measurable_fst) (fun q => hRbmem _))
    _ = 2 * ∫ S, Rb S ∂μ := by
        rw [integral_add, integral_fun_snd, integral_fun_fst]
        · simp; ring
        · exact integrable_of_Icc μ2 (a := -1) (b := 1) (hrad.comp measurable_snd)
            (fun q => hRbmem _)
        · exact integrable_of_Icc μ2 (a := -1) (b := 1) (hrad.comp measurable_fst)
            (fun q => hRbmem _)

lemma affine_csSup (s : Set ℝ) (hs : s.Nonempty) (hb : BddAbove s) (a b : ℝ) (hb0 : 0 ≤ b) :
    sSup ((fun y => a + b * y) '' s) = a + b * sSup s := by
  symm
  exact Monotone.map_csSup_of_continuousAt (f := fun y => a + b * y)
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
    (fun x y hxy => by dsimp only; nlinarith) hs hb


lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have h := sum_neg_bool (m := m) (fun σ => (if σ i then (1 : ℝ) else -1))
  have h2 : ∑ σ : Fin m → Bool, (if (!σ i) then (1 : ℝ) else -1) =
      -∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _
    rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h]
  simp only at h
  linarith

lemma mcd_dev {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (m : ℕ) (hm : 0 < m) (Φ : (Fin m → X) → ℝ) (hΦ : Measurable Φ)
    (hbd : ∀ (S : Fin m → X) (i : Fin m) (a : X), Φ S ≤ Φ (Function.update S i a) + 1 / m)
    (t : ℝ) (ht : 0 < t) :
    (Measure.pi fun _ : Fin m => D) {S | t ≤ Φ S - ∫ S', Φ S' ∂(Measure.pi fun _ : Fin m => D)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have hc : ∀ (i : Fin m) (S : Fin m → X) (a : X), |Φ S - Φ (Function.update S i a)| ≤ 1 / m := by
    intro i S a
    rw [abs_le]; constructor
    · have := hbd (Function.update S i a) i (S i)
      rw [Function.update_idem, Function.update_eq_self] at this
      linarith
    · linarith [hbd S i a]
  have h := RadGauss.RiskBound.mcdiarmid_inequality m (fun _ : Fin m => D) Φ hΦ (fun _ => 1 / m)
    hc t ht
  have hsum : ∑ _i : Fin m, (1 / (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [hsum] at h
  convert h using 3
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

end FoundationsML.ModelSelection.UDMAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.UDMAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h) (m : ℕ) (hm : 0 < m)
    (hsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity H S))
    (hdev : Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' H)))
    (hghost : Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ H,
        GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  classical
  set μ := Measure.pi fun _ : Fin m => D with hμ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set ℓ : (X → ℝ) → X → ℝ := fun p x =>
    if p ∈ H then (if p x ≠ c x then (1 : ℝ) else 0) else 0 with hℓdef
  have hmeasset : ∀ p ∈ H, MeasurableSet {x | p x ≠ c x} := fun p hp =>
    (measurableSet_eq_fun (hH_meas p hp) hc_meas).compl
  have hℓind : ∀ p ∈ H, ℓ p = Set.indicator {x | p x ≠ c x} 1 := by
    intro p hp; funext x
    simp only [hℓdef, hp, if_true, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  have hint : ∀ p ∈ H, ∫ x, ℓ p x ∂D = GeneralizationError D c p := by
    intro p hp
    rw [hℓind p hp, integral_indicator_one (hmeasset p hp)]
    rfl
  have hℓb : ∀ p x, ℓ p x ∈ Set.Icc (0 : ℝ) 1 := by
    intro p x; simp only [hℓdef]; split_ifs <;> norm_num
  have hℓm : ∀ p, Measurable (ℓ p) := by
    intro p
    by_cases hp : p ∈ H
    · rw [hℓind p hp]; exact measurable_one.indicator (hmeasset p hp)
    · have : ℓ p = fun _ => 0 := by funext x; simp [hℓdef, hp]
      rw [this]; exact measurable_const
  have hEmp : ∀ (S : Fin m → X) (p : X → ℝ), p ∈ H → emp ℓ p S = EmpiricalError S c p := by
    intro S p hp
    unfold emp EmpiricalError
    simp only [hℓdef, hp, if_true]
    rw [Finset.sum_boole]; ring
  -- Φ and its identification
  have hΦeq : (fun S : Fin m → X => sSup ((fun p => (∫ x, ℓ p x ∂D) - emp ℓ p S) '' H)) =
      (fun S => sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' H)) := by
    funext S; congr 1; apply Set.image_congr; intro p hp; rw [hint p hp, hEmp S p hp]
  have hΨeq : (fun q : (Fin m → X) × (Fin m → X) => sSup ((fun p => emp ℓ p q.2 - emp ℓ p q.1) '' H)) =
      (fun q => sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' H)) := by
    funext q; congr 1; apply Set.image_congr; intro p hp; rw [hEmp _ p hp, hEmp _ p hp]
  -- Rademacher identity
  have hR : ∀ S : Fin m → X, (1 / (2 : ℝ) ^ m) * ∑ σ, radS H ℓ σ S =
      (1 / 2) * EmpiricalRademacherComplexity H S := by
    intro S
    unfold EmpiricalRademacherComplexity radS
    let τ : (Fin m → Bool) → (Fin m → Bool) := fun σ i => if c (S i) = 1 then !σ i else σ i
    have hτ : Function.Involutive τ := by
      intro σ; funext i; simp only [τ]; split_ifs <;> simp
    let g : (Fin m → Bool) → (X → ℝ) → ℝ := fun σ p =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * p (S i)
    have hbdd : ∀ σ, BddAbove (g σ '' H) := by
      intro σ
      refine ⟨∑ i : Fin m, (1 / (m : ℝ)), ?_⟩
      rintro y ⟨p, hp, rfl⟩
      simp only [g, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rcases hH p hp (S i) with h | h <;> split_ifs <;> rw [h] <;>
        · have : 0 < 1 / (m : ℝ) := by positivity
          nlinarith
    have hne : ∀ σ, (g σ '' H).Nonempty := fun σ => hHne.image _
    have key : ∀ σ : Fin m → Bool,
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (S i)) '' H) =
        (1 / (2 * m)) * ∑ i, (if σ i then (1 : ℝ) else -1) + (1 / 2) * sSup (g (τ σ) '' H) := by
      intro σ
      rw [← affine_csSup _ (hne (τ σ)) (hbdd (τ σ)) _ _ (by norm_num), Set.image_image]
      apply congrArg
      apply Set.image_congr
      intro p hp
      simp only [g, τ, hℓdef, hp, if_true]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rcases hH p hp (S i) with h | h <;> rcases hc (S i) with h' | h' <;>
        rcases Bool.eq_false_or_eq_true (σ i) with hσ | hσ <;> simp [h, h', hσ] <;> norm_num <;> ring
    simp_rw [key]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
    simp only [sum_sign_eq_zero, Finset.sum_const_zero, mul_zero, zero_add]
    have hsw : ∑ σ : Fin m → Bool, sSup (g (τ σ) '' H) = ∑ σ : Fin m → Bool, sSup (g σ '' H) :=
      Fintype.sum_equiv (hτ.toPerm _) _ _ (fun σ => rfl)
    rw [hsw]; simp only [g]; ring
  have hrad : Measurable (fun S : Fin m → X => (1 / (2:ℝ) ^ m) * ∑ σ, radS H ℓ σ S) := by
    have : (fun S : Fin m → X => (1 / (2:ℝ) ^ m) * ∑ σ, radS H ℓ σ S) =
        fun S => (1 / 2) * EmpiricalRademacherComplexity H S := funext hR
    rw [this]; exact hsup.const_mul _
  have hsym := sym_bound D m hm H hHne ℓ hℓb hℓm (by rw [hΦeq]; exact hdev)
    (by rw [hΨeq]; exact hghost) hrad
  rw [hΦeq] at hsym
  simp_rw [hR] at hsym
  rw [integral_const_mul] at hsym
  have hEΦ : ∫ S, sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' H) ∂μ ≤
      RademacherComplexity D H m := by
    unfold RademacherComplexity; rw [← hμ]; linarith
  -- bounded differences
  set Φ := fun S : Fin m → X => sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' H)
    with hΦ
  have hbddΦ : ∀ S : Fin m → X, BddAbove ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' H) := by
    intro S; refine ⟨1, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    have h1 := (hint p hp) ▸ (integral_mono (integrable_of_Icc D (hℓm p) (hℓb p)) (integrable_const (1:ℝ))
      (fun x => (hℓb p x).2))
    have h2 := (hEmp S p hp) ▸ (emp_mem ℓ hℓb hm p S).1
    simp at h1; simp only at h2 ⊢; linarith
  have hbd : ∀ (S : Fin m → X) (i : Fin m) (a : X), Φ S ≤ Φ (Function.update S i a) + 1 / m := by
    intro S i a
    apply csSup_le (hHne.image _)
    rintro y ⟨p, hp, rfl⟩
    have hle : GeneralizationError D c p - EmpiricalError (Function.update S i a) c p ≤
        Φ (Function.update S i a) := le_csSup (hbddΦ _) ⟨p, hp, rfl⟩
    have hdiff : EmpiricalError (Function.update S i a) c p ≤ EmpiricalError S c p + 1 / m := by
      rw [← hEmp _ p hp, ← hEmp _ p hp]
      unfold emp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, ℓ p (Function.update S i a j) =
          ∑ j ∈ Finset.univ.erase i, ℓ p (S j) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self]
      have := hℓb p a; have := hℓb p (S i)
      simp only [Set.mem_Icc] at *
      rw [mul_add, mul_add]
      have : 1 / (m:ℝ) * ℓ p a ≤ 1 / (m:ℝ) * ℓ p (S i) + 1 / m := by
        have h0 : 0 ≤ 1 / (m:ℝ) := by positivity
        nlinarith
      linarith
    show GeneralizationError D c p - EmpiricalError S c p ≤ _
    linarith
  set t := Real.sqrt (Real.log (1 / δ) / (2 * m)) with ht
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hδ, hδ1⟩)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hmc := mcd_dev D m hm Φ hdev hbd t ht0
  have hexp : Real.exp (-2 * m * t ^ 2) = δ := by
    rw [ht, Real.sq_sqrt (by positivity)]
    rw [show -2 * (m:ℝ) * (Real.log (1 / δ) / (2 * m)) = -Real.log (1 / δ) by field_simp]
    rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
  rw [hexp] at hmc
  have hset : {S : Fin m → X | Φ S ≤ RademacherComplexity D H m + t} =
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D H m + t} := by
    ext S
    simp only [Set.mem_setOf_eq, hΦ]
    rw [csSup_le_iff (hbddΦ S) (hHne.image _)]
    constructor
    · intro hS h hh
      have := hS _ ⟨h, hh, rfl⟩
      linarith
    · rintro hS y ⟨p, hp, rfl⟩
      have := hS p hp
      linarith
  have hmeasG : MeasurableSet {S : Fin m → X | Φ S ≤ RademacherComplexity D H m + t} :=
    measurableSet_le hdev measurable_const
  rw [← hset]
  refine ⟨hmeasG, ?_⟩
  have hsub : {S | t ≤ Φ S - ∫ S', Φ S' ∂μ}ᶜ ⊆ {S : Fin m → X | Φ S ≤ RademacherComplexity D H m + t} := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hS
    simp only [Set.mem_setOf_eq]
    have : ∫ S', Φ S' ∂μ ≤ RademacherComplexity D H m := hEΦ
    linarith
  have hmeasB : MeasurableSet {S | t ≤ Φ S - ∫ S', Φ S' ∂μ} :=
    measurableSet_le measurable_const (hdev.sub measurable_const)
  have h1 : μ {S | t ≤ Φ S - ∫ S', Φ S' ∂μ}ᶜ ≥ 1 - ENNReal.ofReal δ := by
    rw [prob_compl_eq_one_sub hmeasB]
    exact tsub_le_tsub_left hmc 1
  have h2 := (h1.le.trans (measure_mono hsub))
  have hfin : μ {S : Fin m → X | Φ S ≤ RademacherComplexity D H m + t} ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono hfin h2
  rw [ENNReal.toReal_sub_of_le (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1.le) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hδ.le] at this
  exact this
