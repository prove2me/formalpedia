-- Prove2me | solution 1 for EthierKurtz.ItoV.pathwise_ito
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:45:43.982438+00:00
-- url     : https://prove2.me/submissions/0cec2a8a-2e3e-4d22-a044-8ed911e7e6d0

import Mathlib


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A real function is bounded. -/
def Bdd (f : Ω → ℝ) : Prop := ∃ B, ∀ ω, |f ω| ≤ B

lemma Bdd.add {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω + g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun ω => (abs_add_le _ _).trans (add_le_add (hA ω) (hB ω))⟩

lemma Bdd.sub {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω - g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun ω => (abs_sub _ _).trans (add_le_add (hA ω) (hB ω))⟩

lemma Bdd.mul {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun ω => f ω * g ω) := by
  obtain ⟨A, hA⟩ := hf; obtain ⟨B, hB⟩ := hg
  refine ⟨A * B, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) ((abs_nonneg _).trans (hA ω))

lemma Bdd.const (c : ℝ) : Bdd (fun _ : Ω => c) := ⟨|c|, fun _ => le_rfl⟩

lemma Bdd.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun ω => by simp⟩
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

lemma Bdd.integrable {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Bdd f)
    (hm : AEStronglyMeasurable f P) : Integrable f P := by
  obtain ⟨B, hB⟩ := hf
  exact Integrable.of_bound hm B (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)

/-- Orthogonality of increments to bounded past-measurable weights (discrete martingale
property, stated without conditional expectations). -/
def OrthoIncr (P : Measure Ω) (𝒢 : Filtration ℕ m0) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ l (W : Ω → ℝ), StronglyMeasurable[𝒢 l] W → Bdd W →
    ∫ ω, W ω * (Y (l + 1) ω - Y l ω) ∂P = 0

variable {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℕ m0}

lemma OrthoIncr.integral_mul_sub {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {l k : ℕ} (hlk : l ≤ k) (W : Ω → ℝ) (hW : StronglyMeasurable[𝒢 l] W) (hWb : Bdd W) :
    ∫ ω, W ω * (Y k ω - Y l ω) ∂P = 0 := by
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : (fun ω => W ω * (Y (k + 1) ω - Y l ω)) =
        fun ω => W ω * (Y k ω - Y l ω) + W ω * (Y (k + 1) ω - Y k ω) := by
      funext ω; ring
    have hWk : StronglyMeasurable[𝒢 k] W := hW.mono (𝒢.mono hk)
    have hWm : StronglyMeasurable W := hW.mono (𝒢.le l)
    have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
    rw [hsplit, integral_add, ih, hO k W hWk hWb, add_zero]
    · exact (hWb.mul ((hYb k).sub (hYb l))).integrable
        ((hWm.mul ((hYm k).sub (hYm l))).aestronglyMeasurable)
    · exact (hWb.mul ((hYb (k+1)).sub (hYb k))).integrable
        ((hWm.mul ((hYm (k+1)).sub (hYm k))).aestronglyMeasurable)

/-- Discrete isometry for martingale transforms. -/
theorem OrthoIncr.integral_sq_transform {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {D : ℕ → Ω → ℝ} (hD : StronglyAdapted 𝒢 D) (hDb : ∀ l, Bdd (D l)) (K : ℕ) :
    ∫ ω, (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 ∂P =
      ∫ ω, ∑ l ∈ range K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  have hDm : ∀ j, StronglyMeasurable (D j) := fun j => (hD j).mono (𝒢.le j)
  -- measurability of partial sums w.r.t. 𝒢 K
  have hSm : ∀ K, StronglyMeasurable[𝒢 K]
      (fun ω => ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) := by
    intro K
    refine Finset.stronglyMeasurable_fun_sum _ fun l hl => ?_
    have hl' : l + 1 ≤ K := Finset.mem_range.mp hl
    exact ((hD l).mono (𝒢.mono (by omega))).mul
      (((hY (l+1)).mono (𝒢.mono hl')).sub ((hY l).mono (𝒢.mono (by omega))))
  have hSb : ∀ K, Bdd (fun ω => ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) := fun K =>
    Bdd.sum _ fun l _ => (hDb l).mul ((hYb (l+1)).sub (hYb l))
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [Finset.sum_range_succ]
    have hexp : (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω) +
        D K ω * (Y (K + 1) ω - Y K ω)) ^ 2) = fun ω =>
        ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
          (2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω))) + (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2 := by
      funext ω; ring
    have hW : StronglyMeasurable[𝒢 K]
        (fun ω => 2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      stronglyMeasurable_const.mul ((hSm K).mul (hD K))
    have hWb : Bdd (fun ω => 2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      (Bdd.const 2).mul ((hSb K).mul (hDb K))
    have i1 : Integrable (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2) P := by
      have := (hSb K).mul (hSb K)
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact ((hSm K).mono (𝒢.le K)).aestronglyMeasurable.mul
        ((hSm K).mono (𝒢.le K)).aestronglyMeasurable
    have i2 : Integrable (fun ω =>
        2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P :=
      (hWb.mul ((hYb (K+1)).sub (hYb K))).integrable
        ((hW.mono (𝒢.le K)).mul ((hYm (K+1)).sub (hYm K))).aestronglyMeasurable
    have i3 : Integrable (fun ω => (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2) P := by
      have := ((hDb K).mul (hDb K)).mul (((hYb (K+1)).sub (hYb K)).mul ((hYb (K+1)).sub (hYb K)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm K).mul (hDm K)).mul
        (((hYm (K+1)).sub (hYm K)).mul ((hYm (K+1)).sub (hYm K)))).aestronglyMeasurable
    have i4 : Integrable (fun ω => ∑ l ∈ range K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
      refine integrable_finsetSum _ fun l _ => ?_
      have := ((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm l).mul (hDm l)).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).aestronglyMeasurable
    have i12 : Integrable (fun ω => (∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
        2 * ((∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P := i1.add i2
    rw [hexp, integral_add i12 i3, integral_add i1 i2, hO K _ hW hWb, ih,
      integral_add i4 i3]
    simp


/-- Discrete isometry for martingale transforms on an index window `[a, b)`. -/
theorem OrthoIncr.integral_sq_transform_Ico {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l))
    {D : ℕ → Ω → ℝ} (a : ℕ) (hD : ∀ l, a ≤ l → StronglyMeasurable[𝒢 l] (D l))
    (hDb : ∀ l, Bdd (D l)) (b : ℕ) (hab : a ≤ b) :
    ∫ ω, (∑ l ∈ Ico a b, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 ∂P =
      ∫ ω, ∑ l ∈ Ico a b, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  have hDm : ∀ j, a ≤ j → StronglyMeasurable (D j) := fun j hj => (hD j hj).mono (𝒢.le j)
  have hSm : ∀ K, a ≤ K → StronglyMeasurable[𝒢 K]
      (fun ω => ∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) := by
    intro K _
    refine Finset.stronglyMeasurable_fun_sum _ fun l hl => ?_
    have hl' := Finset.mem_Ico.mp hl
    exact ((hD l hl'.1).mono (𝒢.mono (by omega))).mul
      (((hY (l+1)).mono (𝒢.mono (by omega))).sub ((hY l).mono (𝒢.mono (by omega))))
  have hSb : ∀ K, Bdd (fun ω => ∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) := fun K =>
    Bdd.sum _ fun l _ => (hDb l).mul ((hYb (l+1)).sub (hYb l))
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    simp only [Finset.sum_Ico_succ_top hK]
    have hexp : (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω) +
        D K ω * (Y (K + 1) ω - Y K ω)) ^ 2) = fun ω =>
        ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
          (2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω))) + (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2 := by
      funext ω; ring
    have hW : StronglyMeasurable[𝒢 K]
        (fun ω => 2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      stronglyMeasurable_const.mul ((hSm K hK).mul (hD K hK))
    have hWb : Bdd (fun ω => 2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω)) :=
      (Bdd.const 2).mul ((hSb K).mul (hDb K))
    have i1 : Integrable (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2) P := by
      have := (hSb K).mul (hSb K)
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact ((hSm K hK).mono (𝒢.le K)).aestronglyMeasurable.mul
        ((hSm K hK).mono (𝒢.le K)).aestronglyMeasurable
    have i2 : Integrable (fun ω =>
        2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P :=
      (hWb.mul ((hYb (K+1)).sub (hYb K))).integrable
        ((hW.mono (𝒢.le K)).mul ((hYm (K+1)).sub (hYm K))).aestronglyMeasurable
    have i3 : Integrable (fun ω => (D K ω) ^ 2 * (Y (K + 1) ω - Y K ω) ^ 2) P := by
      have := ((hDb K).mul (hDb K)).mul (((hYb (K+1)).sub (hYb K)).mul ((hYb (K+1)).sub (hYb K)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm K hK).mul (hDm K hK)).mul
        (((hYm (K+1)).sub (hYm K)).mul ((hYm (K+1)).sub (hYm K)))).aestronglyMeasurable
    have i4 : Integrable (fun ω => ∑ l ∈ Ico a K, (D l ω) ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
      refine integrable_finsetSum _ fun l hl => ?_
      have hl' := (Finset.mem_Ico.mp hl).1
      have := ((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      refine (this.integrable ?_).congr (ae_of_all _ fun ω => by ring)
      exact (((hDm l hl').mul (hDm l hl')).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).aestronglyMeasurable
    have i12 : Integrable (fun ω => (∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) ^ 2 +
        2 * ((∑ l ∈ Ico a K, D l ω * (Y (l + 1) ω - Y l ω)) * D K ω) *
            (Y (K + 1) ω - Y K ω)) P := i1.add i2
    rw [hexp, integral_add i12 i3, integral_add i1 i2, hO K _ hW hWb, ih,
      integral_add i4 i3]
    simp

lemma sq_sum_eq_Ico (a : ℕ → ℝ) (K : ℕ) :
    (∑ l ∈ range K, a l) ^ 2 =
      ∑ l ∈ range K, (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑ l ∈ range (K + 1), (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) (K + 1), a j)) =
        ∑ l ∈ range K, (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) +
          ∑ l ∈ range K, 2 * a l * a K + a K ^ 2 := by
      rw [Finset.sum_range_succ]
      have : ∀ l ∈ range K, a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) (K + 1), a j) =
          (a l ^ 2 + 2 * (a l * ∑ j ∈ Ico (l + 1) K, a j)) + 2 * a l * a K := by
        intro l hl
        have hl' := Finset.mem_range.mp hl
        rw [Finset.sum_Ico_succ_top (by omega)]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.Ico_self, Finset.sum_empty]
      ring
    have h2 : ∑ l ∈ range K, 2 * a l * a K = 2 * (∑ l ∈ range K, a l) * a K := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2, ← ih, Finset.sum_range_succ]; ring

lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ K hK ih => rw [Finset.sum_Ico_succ_top hK, ih]; ring


lemma Bdd.integrable' {f : Ω → ℝ} (hf : Bdd f) (hm : StronglyMeasurable f) : Integrable f P :=
  hf.integrable hm.aestronglyMeasurable

lemma Bdd.congr' {f g : Ω → ℝ} (hf : Bdd f) (h : ∀ ω, f ω = g ω) : Bdd g := by
  obtain ⟨B, hB⟩ := hf; exact ⟨B, fun ω => (h ω) ▸ hB ω⟩

lemma Bdd.of_abs_le {f : Ω → ℝ} {C : ℝ} (h : ∀ ω, |f ω| ≤ C) : Bdd f := ⟨C, h⟩

/-- Fourth-moment bound for discrete quadratic variation of a bounded martingale. -/
theorem OrthoIncr.integral_sq_qv_le {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) {C : ℝ} (hYC : ∀ l ω, |Y l ω| ≤ C) (K : ℕ) :
    ∫ ω, (∑ l ∈ range K, (Y (l + 1) ω - Y l ω) ^ 2) ^ 2 ∂P ≤
      12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P := by
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, hYC l⟩
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  set d : ℕ → Ω → ℝ := fun l ω => Y (l + 1) ω - Y l ω with hd
  have hdb : ∀ l, Bdd (d l) := fun l => (hYb (l+1)).sub (hYb l)
  have hdm : ∀ l, StronglyMeasurable (d l) := fun l => (hYm (l+1)).sub (hYm l)
  have hdC : ∀ l ω, d l ω ^ 2 ≤ 4 * C ^ 2 := by
    intro l ω
    have h1 := hYC (l+1) ω; have h2 := hYC l ω
    have : |d l ω| ≤ 2 * C := by
      simp only [hd]; exact (abs_sub _ _).trans (by linarith)
    have h0 : 0 ≤ |d l ω| := abs_nonneg _
    nlinarith [sq_abs (d l ω)]
  have hdiffC : ∀ a b ω, (Y a ω - Y b ω) ^ 2 ≤ 4 * C ^ 2 := by
    intro a b ω
    have h1 := hYC a ω; have h2 := hYC b ω
    have : |Y a ω - Y b ω| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
    have h0 : 0 ≤ |Y a ω - Y b ω| := abs_nonneg _
    nlinarith [sq_abs (Y a ω - Y b ω)]
  have hint2 : ∀ l, Integrable (fun ω => d l ω ^ 2) P := fun l =>
    (((hdb l).mul (hdb l)).integrable' ((hdm l).mul (hdm l))).congr
      (ae_of_all _ fun ω => by simp only; ring)
  -- step 1: pointwise expansion
  have hpt : ∀ ω, (∑ l ∈ range K, d l ω ^ 2) ^ 2 =
      ∑ l ∈ range K, (d l ω ^ 2 * d l ω ^ 2 + 2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) := by
    intro ω; rw [sq_sum_eq_Ico]; congr 1; funext l; ring
  have hintSum : ∀ l, Integrable (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) P := fun l =>
    integrable_finsetSum _ fun j _ => hint2 j
  have hbddSum : ∀ l, Bdd (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) := fun l =>
    Bdd.sum _ fun j _ => (hdb j).mul (hdb j) |>.congr' (fun ω => by ring)
  have hsmSum : ∀ l, StronglyMeasurable (fun ω => ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) := fun l =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (hdm j).pow 2
  have hint4 : ∀ l, Integrable (fun ω => d l ω ^ 2 * d l ω ^ 2) P := fun l =>
    (((hdb l).mul (hdb l)).mul ((hdb l).mul (hdb l))).integrable'
      (((hdm l).mul (hdm l)).mul ((hdm l).mul (hdm l))) |>.congr (ae_of_all _ fun ω => by ring)
  have hintX : ∀ l, Integrable (fun ω => d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2) P :=
    fun l => (((hdb l).mul (hdb l)).mul (hbddSum l)).integrable'
      (((hdm l).mul (hdm l)).mul (hsmSum l)) |>.congr (ae_of_all _ fun ω => by ring)
  -- step 3: cross terms
  have hcross : ∀ l ∈ range K, ∫ ω, d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2 ∂P ≤
      ∫ ω, 4 * C ^ 2 * d l ω ^ 2 ∂P := by
    intro l hl
    have hlK : l + 1 ≤ K := Finset.mem_range.mp hl
    have hiso := hO.integral_sq_transform_Ico hY hYb (D := fun _ => d l) (l + 1)
      (fun j hj => by
        have : StronglyMeasurable[𝒢 (l+1)] (d l) :=
          (hY (l+1)).sub ((hY l).mono (𝒢.mono (Nat.le_succ l)))
        exact this.mono (𝒢.mono hj))
      (fun _ => hdb l) K hlK
    have e1 : ∀ ω, (∑ j ∈ Ico (l + 1) K, d l ω * (Y (j + 1) ω - Y j ω)) ^ 2 =
        d l ω ^ 2 * (Y K ω - Y (l + 1) ω) ^ 2 := by
      intro ω; rw [← Finset.mul_sum, sum_Ico_telescope (fun j => Y j ω) hlK]; ring
    have e2 : ∀ ω, ∑ j ∈ Ico (l + 1) K, d l ω ^ 2 * (Y (j + 1) ω - Y j ω) ^ 2 =
        d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2 := by
      intro ω; rw [Finset.mul_sum]
    simp only [e1, e2] at hiso
    rw [← hiso]
    refine integral_mono ?_ ((hint2 l).const_mul _) fun ω => ?_
    · exact (((hdb l).mul (hdb l)).mul (((hYb K).sub (hYb (l+1))).mul
        ((hYb K).sub (hYb (l+1))))).integrable' (((hdm l).mul (hdm l)).mul
        (((hYm K).sub (hYm (l+1))).mul ((hYm K).sub (hYm (l+1))))) |>.congr
        (ae_of_all _ fun ω => by simp only; ring)
    · have := hdiffC K (l+1) ω
      have h0 : 0 ≤ d l ω ^ 2 := sq_nonneg _
      nlinarith
  have hfour : ∀ l, ∫ ω, d l ω ^ 2 * d l ω ^ 2 ∂P ≤ ∫ ω, 4 * C ^ 2 * d l ω ^ 2 ∂P := by
    intro l
    refine integral_mono (hint4 l) ((hint2 l).const_mul _) fun ω => ?_
    have := hdC l ω
    have h0 : 0 ≤ d l ω ^ 2 := sq_nonneg _
    nlinarith
  -- step 2 and 5
  have hisoOne := hO.integral_sq_transform hY hYb (D := fun _ _ => 1)
    (fun _ => stronglyMeasurable_const) (fun _ => Bdd.const 1) K
  simp only [one_mul, one_pow] at hisoOne
  have e : ∀ ω, ∑ x ∈ range K, (Y (x + 1) ω - Y x ω) = Y K ω - Y 0 ω := fun ω =>
    Finset.sum_range_sub (fun j => Y j ω) K
  simp only [e] at hisoOne
  show ∫ ω, (∑ l ∈ range K, d l ω ^ 2) ^ 2 ∂P ≤ 12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P
  rw [hisoOne, ← integral_const_mul]
  show _ ≤ ∫ ω, 12 * C ^ 2 * ∑ x ∈ range K, d x ω ^ 2 ∂P
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun l _ => (hint2 l).const_mul _]
  simp_rw [hpt]
  have hintX2 : ∀ l, Integrable (fun ω => 2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) P :=
    fun l => (hintX l).const_mul 2
  have hint5 : ∀ l, Integrable (fun ω => d l ω ^ 2 * d l ω ^ 2 +
      2 * (d l ω ^ 2 * ∑ j ∈ Ico (l + 1) K, d j ω ^ 2)) P := fun l => (hint4 l).add (hintX2 l)
  rw [integral_finsetSum _ fun l _ => hint5 l]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [integral_add (hint4 l) (hintX2 l), integral_const_mul, integral_const_mul]
  have h1 := hfour l
  have h2 := hcross l hl
  rw [integral_const_mul] at h1 h2
  linarith


/-- Weak-type Doob maximal inequality for bounded orthogonal-increment sequences. -/
theorem OrthoIncr.maximal_ineq {Y : ℕ → Ω → ℝ} (hO : OrthoIncr P 𝒢 Y)
    (hY : StronglyAdapted 𝒢 Y) (hYb : ∀ l, Bdd (Y l)) (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|} ≤
      ENNReal.ofReal (∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P) := by
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hY j).mono (𝒢.le j)
  set f : ℕ → Ω → ℝ := fun l ω => (Y l ω - Y 0 ω) ^ 2 with hf
  have hfa : StronglyAdapted 𝒢 f := fun l =>
    ((hY l).sub ((hY 0).mono (𝒢.mono (Nat.zero_le l)))).pow 2
  have hfb : ∀ l, Bdd (f l) := fun l =>
    (((hYb l).sub (hYb 0)).mul ((hYb l).sub (hYb 0))).congr' (fun ω => by simp only [hf]; ring)
  have hfi : ∀ l, Integrable (f l) P := fun l => (hfb l).integrable' ((hfa l).mono (𝒢.le l))
  have hsub : Submartingale f 𝒢 P := by
    refine submartingale_of_setIntegral_le_succ hfa hfi fun l s hs => ?_
    have hsm : MeasurableSet s := 𝒢.le l s hs
    set W : Ω → ℝ := s.indicator (fun ω => 2 * (Y l ω - Y 0 ω)) with hW
    have hWm : StronglyMeasurable[𝒢 l] W :=
      (stronglyMeasurable_const.mul ((hY l).sub ((hY 0).mono (𝒢.mono (Nat.zero_le l))))).indicator hs
    have hWb : Bdd W := by
      obtain ⟨B, hB⟩ := (Bdd.const 2).mul ((hYb l).sub (hYb 0))
      refine ⟨max B 0, fun ω => ?_⟩
      simp only [hW, Set.indicator]
      split_ifs
      · exact (hB ω).trans (le_max_left _ _)
      · simp
    have h0 := hO l W hWm hWb
    have hd2 : Integrable (fun ω => (Y (l+1) ω - Y l ω) ^ 2) P :=
      ((((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l))).integrable'
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))).congr
        (ae_of_all _ fun ω => by simp only; ring)
    have hWi : Integrable (fun ω => W ω * (Y (l + 1) ω - Y l ω)) P :=
      (hWb.mul ((hYb (l+1)).sub (hYb l))).integrable'
        ((hWm.mono (𝒢.le l)).mul ((hYm (l+1)).sub (hYm l)))
    have key : ∀ ω, s.indicator (f (l + 1)) ω = s.indicator (f l) ω +
        s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω + W ω * (Y (l + 1) ω - Y l ω) := by
      intro ω
      simp only [hW, hf, Set.indicator]
      split_ifs <;> ring
    rw [← integral_indicator hsm, ← integral_indicator hsm]
    have hA : Integrable (fun ω => s.indicator (f l) ω) P := (hfi l).indicator hsm
    have hB : Integrable (fun ω => s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω) P :=
      hd2.indicator hsm
    have hAB : Integrable (fun ω => s.indicator (f l) ω +
        s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω) P := hA.add hB
    rw [integral_congr_ae (ae_of_all _ key), integral_add hAB hWi, integral_add hA hB, h0]
    have : 0 ≤ ∫ ω, s.indicator (fun ω => (Y (l+1) ω - Y l ω) ^ 2) ω ∂P :=
      integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ => sq_nonneg _) ω
    linarith
  have hnn : 0 ≤ f := fun l ω => sq_nonneg _
  have hmax := MeasureTheory.maximal_ineq hsub hnn (ε := (ε ^ 2).toNNReal) K
  have hsubset : {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|} ⊆
      {ω | (((ε ^ 2).toNNReal : ℝ≥0) : ℝ) ≤
        (range (K + 1)).sup' nonempty_range_add_one fun k => f k ω} := by
    intro ω ⟨l, hl, hle⟩
    simp only [Set.mem_ofPred_eq]
    have hlm : l ∈ range (K + 1) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) hlm)
    simp only [hf]
    rw [Real.coe_toNNReal _ (sq_nonneg ε)]
    have := sq_abs (Y l ω - Y 0 ω)
    nlinarith
  calc ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l ≤ K, ε ≤ |Y l ω - Y 0 ω|}
      ≤ ((ε ^ 2).toNNReal : ℝ≥0∞) * P {ω | (((ε ^ 2).toNNReal : ℝ≥0) : ℝ) ≤
        (range (K + 1)).sup' nonempty_range_add_one fun k => f k ω} := by
        rw [ENNReal.ofReal]; gcongr
    _ ≤ _ := hmax
    _ ≤ ENNReal.ofReal (∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P) := by
        exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hfi K) (ae_of_all _ fun ω => hnn K ω))

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Refinement of a step sum by an integer factor. -/
lemma sum_refine (a : ℕ → ℝ) (Y : ℕ → ℝ) (n L : ℕ) (hL : 0 < L) :
    ∑ k ∈ range n, a k * (Y ((k + 1) * L) - Y (k * L)) =
      ∑ l ∈ range (n * L), a (l / L) * (Y (l + 1) - Y l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show (n + 1) * L = n * L + L by ring,
      ← Finset.sum_range_add_sum_Ico _ (by omega : n * L ≤ n * L + L)]
    congr 1
    have : ∀ l ∈ Ico (n * L) (n * L + L), a (l / L) * (Y (l + 1) - Y l) =
        a n * (Y (l + 1) - Y l) := by
      intro l hl
      have hl' := Finset.mem_Ico.mp hl
      have : l / L = n := Nat.div_eq_of_lt_le (by linarith [hl'.1]) (by linarith [hl'.2])
      rw [this]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_Ico_telescope _ (by omega)]

/-- Uniform partition step sum `∑_{k<n} H(ks/n) (N((k+1)s/n) - N(ks/n))`. -/
noncomputable def uSum (H N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, H (k * s / n) ω * (N ((k + 1) * s / n) ω - N (k * s / n) ω)

/-- Martingale increments are orthogonal to bounded past-measurable weights. -/
lemma Martingale.integral_mul_sub_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 m0} {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {a b : ℝ≥0}
    (hab : a ≤ b) {W : Ω → ℝ} (hW : StronglyMeasurable[ℱ a] W) (hWb : Bdd W) :
    ∫ ω, W ω * (N b ω - N a ω) ∂P = 0 := by
  obtain ⟨B, hB⟩ := hWb
  have hWi : ∀ c, Integrable (fun ω => W ω * N c ω) P := fun c =>
    (hN.integrable c).bdd_mul (hW.mono (ℱ.le a)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hB ω)
  have h1 : ∫ ω, W ω * N b ω ∂P = ∫ ω, W ω * N a ω ∂P := by
    rw [← integral_condExp (ℱ.le a) (f := fun ω => W ω * N b ω)]
    refine integral_congr_ae ?_
    have := condExp_mul_of_stronglyMeasurable_left (m := ℱ a) (μ := P) hW (hWi b)
      (hN.integrable b)
    filter_upwards [this, hN.condExp_ae_eq hab] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change P[W * N b | ℱ a] ω = _
    rw [h1, h2]
  simp_rw [mul_sub]
  rw [integral_sub (hWi b) (hWi a), h1, sub_self]


/-- The discrete filtration sampled along a monotone sequence of times. -/
def gridFiltration (ℱ : Filtration ℝ≥0 m0) (g : ℕ → ℝ≥0) (hg : Monotone g) : Filtration ℕ m0 :=
  ⟨fun l => ℱ (g l), fun _ _ h => ℱ.mono (hg h), fun l => ℱ.le (g l)⟩

lemma gridFiltration_apply (ℱ : Filtration ℝ≥0 m0) (g : ℕ → ℝ≥0) (hg : Monotone g) (l : ℕ) :
    gridFiltration ℱ g hg l = ℱ (g l) := rfl

lemma monotone_grid (s : ℝ≥0) (K : ℕ) : Monotone (fun l : ℕ => (l : ℝ≥0) * s / K) := by
  intro i j h
  simp only
  gcongr

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m0}

lemma mart_orthoIncr_grid {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    (g : ℕ → ℝ≥0) (hg : Monotone g) :
    OrthoIncr P (gridFiltration ℱ g hg) (fun l => N (g l)) := by
  intro l W hW hWb
  exact Martingale.integral_mul_sub_eq_zero hN (hg (Nat.le_succ l)) hW hWb

lemma mart_stronglyAdapted_grid {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P)
    (g : ℕ → ℝ≥0) (hg : Monotone g) :
    StronglyAdapted (gridFiltration ℱ g hg) (fun l => N (g l)) := fun l =>
  hN.stronglyAdapted (g l)

lemma grid_coarse_eq (s : ℝ≥0) (n L k : ℕ) (hn : 0 < n) (hL : 0 < L) :
    ((k * L : ℕ) : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) = (k : ℝ≥0) * s / n := by
  push_cast
  have hL' : (L : ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
  rw [mul_comm (k : ℝ≥0) (L : ℝ≥0), mul_assoc, mul_comm (n : ℝ≥0) (L : ℝ≥0),
    mul_div_mul_left _ _ hL']

/-- Core refinement estimate: refining a uniform partition by the factor `L` changes the
Itô sum by an `L²` amount controlled by the oscillation `δ` of the integrand. -/
theorem uSum_refine_sq_le {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (s : ℝ≥0) (n L : ℕ) (hn : 0 < n) (hL : 0 < L) (δ : Ω → ℝ) (hδm : StronglyMeasurable δ)
    (hδb : Bdd δ)
    (hδ : ∀ l < n * L, ∀ ω, |H ((l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0)) ω -
      H (((l / L : ℕ) : ℝ≥0) * s / n) ω| ≤ δ ω) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, (uSum H N s (n * L) ω - uSum H N s n ω) ^ 2 ∂P ≤
      lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 24 * C ^ 4 / lam := by
  set K := n * L with hK
  set g : ℕ → ℝ≥0 := fun l => (l : ℝ≥0) * s / (K : ℝ≥0) with hg
  have hgm : Monotone g := monotone_grid s K
  set 𝒢 := gridFiltration ℱ g hgm
  set Y : ℕ → Ω → ℝ := fun l => N (g l) with hY
  have hO : OrthoIncr P 𝒢 Y := mart_orthoIncr_grid hN g hgm
  have hYa : StronglyAdapted 𝒢 Y := mart_stronglyAdapted_grid hN g hgm
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, fun ω => hNC _ ω⟩
  set D : ℕ → Ω → ℝ := fun l ω => H (g l) ω - H (((l / L : ℕ) : ℝ≥0) * s / n) ω with hD
  have hcoarse : ∀ l, ((l / L : ℕ) : ℝ≥0) * s / n ≤ g l := by
    intro l
    rw [← grid_coarse_eq s n L (l / L) hn hL]
    exact hgm (Nat.div_mul_le_self l L)
  have hDa : StronglyAdapted 𝒢 D := fun l =>
    (hH (g l)).sub ((hH _).mono (ℱ.mono (hcoarse l)))
  have hDb : ∀ l, Bdd (D l) := fun l => ⟨C + C, fun ω =>
    (abs_sub _ _).trans (add_le_add (hHC _ ω) (hHC _ ω))⟩
  -- express the difference as a martingale transform
  have hdiff : ∀ ω, uSum H N s K ω - uSum H N s n ω =
      ∑ l ∈ range K, D l ω * (Y (l + 1) ω - Y l ω) := by
    intro ω
    have h1 : uSum H N s n ω = ∑ k ∈ range n, H ((k : ℝ≥0) * s / n) ω *
        (Y ((k + 1) * L) ω - Y (k * L) ω) := by
      unfold uSum
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hY, hg]
      rw [grid_coarse_eq s n L (k + 1) hn hL, grid_coarse_eq s n L k hn hL]
      push_cast; ring_nf
    rw [h1, sum_refine (fun k => H ((k : ℝ≥0) * s / n) ω) (fun l => Y l ω) n L hL]
    unfold uSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hD, hY, hg]
    push_cast
    ring
  have hiso := hO.integral_sq_transform hYa hYb hDa hDb K
  simp only [← hdiff] at hiso
  rw [hiso]
  -- pointwise AM-GM bound
  set V : Ω → ℝ := fun ω => ∑ l ∈ range K, (Y (l + 1) ω - Y l ω) ^ 2 with hV
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j => (hYa j).mono (𝒢.le j)
  have hVm : StronglyMeasurable V :=
    Finset.stronglyMeasurable_fun_sum _ fun l _ => ((hYm (l+1)).sub (hYm l)).pow 2
  have hVb : Bdd V := Bdd.sum _ fun l _ =>
    (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l))).congr' (fun ω => by ring)
  have hpt : ∀ ω, ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ≤
      lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2 := by
    intro ω
    have h1 : ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ≤ δ ω ^ 2 * V ω := by
      rw [hV, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      have := hδ l hl' ω
      have h2 : D l ω ^ 2 ≤ δ ω ^ 2 := by
        have h0 : 0 ≤ |D l ω| := abs_nonneg _
        rw [← sq_abs (D l ω)]
        exact pow_le_pow_left₀ h0 this 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h3 : δ ω ^ 2 * V ω ≤ lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2 := by
      have key : 2 * lam * (δ ω ^ 2 * V ω) ≤
          2 * lam * (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) := by
        have e : 2 * lam * (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) =
            lam ^ 2 * δ ω ^ 4 + V ω ^ 2 := by field_simp
        rw [e]; nlinarith [sq_nonneg (lam * δ ω ^ 2 - V ω)]
      exact le_of_mul_le_mul_left key (by positivity)
    linarith
  have hint1 : Integrable (fun ω => ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2) P := by
    refine integrable_finsetSum _ fun l _ => ?_
    exact (((hDb l).mul (hDb l)).mul (((hYb (l+1)).sub (hYb l)).mul ((hYb (l+1)).sub (hYb l)))
      ).integrable' ((((hDa l).mono (𝒢.le l)).mul ((hDa l).mono (𝒢.le l))).mul
        (((hYm (l+1)).sub (hYm l)).mul ((hYm (l+1)).sub (hYm l)))) |>.congr
        (ae_of_all _ fun ω => by ring)
  have hint4 : Integrable (fun ω => δ ω ^ 4) P :=
    ((hδb.mul hδb).mul (hδb.mul hδb)).integrable' ((hδm.mul hδm).mul (hδm.mul hδm)) |>.congr
      (ae_of_all _ fun ω => by ring)
  have hintV : Integrable (fun ω => V ω ^ 2) P :=
    (hVb.mul hVb).integrable' (hVm.mul hVm) |>.congr (ae_of_all _ fun ω => by ring)
  have hV2 : ∫ ω, V ω ^ 2 ∂P ≤ 48 * C ^ 4 := by
    have h := hO.integral_sq_qv_le hYa (fun l ω => hNC _ ω) K
    have h2 : ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P ≤ 4 * C ^ 2 := by
      have : ∀ ω, (Y K ω - Y 0 ω) ^ 2 ≤ 4 * C ^ 2 := by
        intro ω
        have h1 := hNC (g K) ω; have h2 := hNC (g 0) ω
        have : |Y K ω - Y 0 ω| ≤ 2 * C := (abs_sub _ _).trans (by simp only [hY]; linarith)
        nlinarith [sq_abs (Y K ω - Y 0 ω), abs_nonneg (Y K ω - Y 0 ω)]
      calc ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P ≤ ∫ ω, 4 * C ^ 2 ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
              (integrable_const _) (ae_of_all _ this)
        _ = 4 * C ^ 2 := by simp
    calc ∫ ω, V ω ^ 2 ∂P ≤ 12 * C ^ 2 * ∫ ω, (Y K ω - Y 0 ω) ^ 2 ∂P := h
      _ ≤ 12 * C ^ 2 * (4 * C ^ 2) := by gcongr
      _ = 48 * C ^ 4 := by ring
  calc ∫ ω, ∑ l ∈ range K, D l ω ^ 2 * (Y (l + 1) ω - Y l ω) ^ 2 ∂P
      ≤ ∫ ω, (lam / 2 * δ ω ^ 4 + 1 / (2 * lam) * V ω ^ 2) ∂P :=
        integral_mono hint1 ((hint4.const_mul _).add (hintV.const_mul _)) hpt
    _ = lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 1 / (2 * lam) * ∫ ω, V ω ^ 2 ∂P := by
        rw [integral_add (hint4.const_mul _) (hintV.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 1 / (2 * lam) * (48 * C ^ 4) := by
        gcongr
    _ = lam / 2 * ∫ ω, δ ω ^ 4 ∂P + 24 * C ^ 4 / lam := by
        field_simp; ring


/-- Uniform continuity of a continuous path on `[0, T]`. -/
lemma exists_uc {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ T → v ≤ T → dist u v < δ → |f u - f v| ≤ ε := by
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun u v hu hv huv => ?_⟩
  have := h u ⟨zero_le, hu⟩ v ⟨zero_le, hv⟩ huv
  rw [Real.dist_eq] at this
  exact this.le

/-- Uniform dominated convergence over an arbitrary index family. -/
lemma udct {ι : Type*} (F : ℕ → ι → Ω → ℝ) (hFm : ∀ n i, StronglyMeasurable (F n i)) (B : ℝ)
    (hFb : ∀ n i ω, |F n i ω| ≤ B)
    (hF0 : ∀ ω, ∀ ε > 0, ∃ n0, ∀ n ≥ n0, ∀ i, |F n i ω| ≤ ε) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ i, ∫ ω, |F n i ω| ∂P ≤ η := by
  intro η hη
  by_contra hcon
  push Not at hcon
  choose nj hnj ij hij using hcon
  set G : ℕ → Ω → ℝ := fun j ω => ‖F (nj j) (ij j) ω‖ with hG
  have hlim : ∀ ω, Tendsto (fun j => G j ω) atTop (𝓝 0) := by
    intro ω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n0, hn0⟩ := hF0 ω (ε / 2) (by positivity)
    refine ⟨n0, fun j hj => ?_⟩
    have := hn0 (nj j) ((hnj j).trans' hj) (ij j)
    simp only [hG, Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    linarith
  have hT := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => B)
    (fun j => (hFm (nj j) (ij j)).norm.aestronglyMeasurable) (integrable_const B)
    (fun j => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hFb (nj j) (ij j) ω)
    (ae_of_all _ hlim)
  simp only [integral_zero, Real.norm_eq_abs] at hT
  have := (hT.eventually (gt_mem_nhds hη)).exists
  obtain ⟨j, hj⟩ := this
  exact absurd (hij j) (not_lt.mpr hj.le)


lemma grid_dist (s : ℝ≥0) (n L l : ℕ) (hn : 0 < n) (hL : 0 < L) :
    dist ((l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0)) (((l / L : ℕ) : ℝ≥0) * s / n) ≤ s / n := by
  rw [NNReal.dist_eq]
  have h1 : ((l / L : ℕ) : ℝ) * L ≤ l := by exact_mod_cast Nat.div_mul_le_self l L
  have h2 : (l : ℝ) < ((l / L : ℕ) + 1 : ℝ) * L := by
    have := Nat.lt_div_mul_add (a := l) hL
    exact_mod_cast (by linarith [this] : l < (l / L + 1) * L)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : (0 : ℝ) ≤ s := s.2
  push_cast
  set a : ℝ := ((l / L : ℕ) : ℝ)
  have e : (l : ℝ) * s / (n * L) - a * s / n = ((l : ℝ) - a * L) * s / (n * L) := by
    field_simp
  rw [e, abs_of_nonneg (by apply div_nonneg; apply mul_nonneg; linarith; exact hs; positivity)]
  rw [div_le_div_iff₀ (by positivity) hn']
  have : ((l : ℝ) - a * L) * s ≤ L * s := by
    apply mul_le_mul_of_nonneg_right _ hs; nlinarith
  nlinarith

lemma uSum_stronglyMeasurable {H N : ℝ≥0 → Ω → ℝ} (hH : ∀ t, StronglyMeasurable (H t))
    (hN : ∀ t, StronglyMeasurable (N t)) (s : ℝ≥0) (n : ℕ) :
    StronglyMeasurable (uSum H N s n) := by
  unfold uSum
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hH _).mul ((hN _).sub (hN _))

lemma uSum_bdd {H N : ℝ≥0 → Ω → ℝ} {C : ℝ} (hHC : ∀ t ω, |H t ω| ≤ C)
    (hNC : ∀ t ω, |N t ω| ≤ C) (s : ℝ≥0) (n : ℕ) : Bdd (uSum H N s n) := by
  unfold uSum
  exact Bdd.sum _ fun k _ => Bdd.mul (show Bdd (H _) from ⟨C, hHC _⟩)
    (Bdd.sub (show Bdd (N _) from ⟨C, hNC _⟩) (show Bdd (N _) from ⟨C, hNC _⟩))

/-- Uniform `L²`-Cauchy property of uniform-partition Itô sums on `[0, T]`. -/
theorem uSum_refine_small {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (hHc : ∀ ω, Continuous (fun t => H t ω)) (T : ℝ≥0) :
    ∀ η > 0, ∃ n0, ∀ n ≥ n0, ∀ L, 0 < L → ∀ s ≤ T,
      ∫ ω, (uSum H N s (n * L) ω - uSum H N s n ω) ^ 2 ∂P ≤ η := by
  intro η hη
  have hHm : ∀ t, StronglyMeasurable (H t) := fun t => (hH t).mono (ℱ.le t)
  -- oscillation function
  let ι := {p : ℝ≥0 × ℕ // p.1 ≤ T ∧ 0 < p.2}
  let osc : ℕ → ι → ℕ → Ω → ℝ := fun n i l ω =>
    |H ((l : ℝ≥0) * i.1.1 / ((n * i.1.2 : ℕ) : ℝ≥0)) ω - H (((l / i.1.2 : ℕ) : ℝ≥0) * i.1.1 / n) ω|
  let δ : ℕ → ι → Ω → ℝ := fun n i ω =>
    (range (n * i.1.2 + 1)).sup' nonempty_range_add_one (fun l => osc n i l ω)
  have hδm : ∀ n i, StronglyMeasurable (δ n i) := by
    intro n i
    refine Measurable.stronglyMeasurable ?_
    exact Finset.measurable_range_sup'' fun k _ =>
      (((hHm _).sub (hHm _)).measurable).abs
  have hosc0 : ∀ n i l ω, 0 ≤ osc n i l ω := fun n i l ω => abs_nonneg _
  have hδ0' : ∀ n i ω, 0 ≤ δ n i ω := fun n i ω =>
    (hosc0 n i 0 ω).trans (Finset.le_sup' (fun l => osc n i l ω)
      (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hδb : ∀ n i ω, |δ n i ω| ≤ 2 * C := by
    intro n i ω
    rw [abs_of_nonneg (hδ0' n i ω)]
    refine Finset.sup'_le _ _ fun l _ => ?_
    calc osc n i l ω ≤ |H ((l : ℝ≥0) * i.1.1 / ((n * i.1.2 : ℕ) : ℝ≥0)) ω| +
          |H (((l / i.1.2 : ℕ) : ℝ≥0) * i.1.1 / n) ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (hHC _ ω) (hHC _ ω)
      _ = 2 * C := by ring
  have hδ0 : ∀ ω, ∀ ε > 0, ∃ n0, ∀ n ≥ n0, ∀ i, |δ n i ω| ≤ ε := by
    intro ω ε hε
    obtain ⟨r, hr, hrε⟩ := exists_uc (hHc ω) T hε
    obtain ⟨n0, hn0⟩ := exists_nat_gt ((T : ℝ) / r)
    refine ⟨n0 + 1, fun n hn i => ?_⟩
    have hn1 : 0 < n := by omega
    rw [abs_of_nonneg (hδ0' n i ω)]
    refine Finset.sup'_le _ _ fun l hl => ?_
    have hl' : l ≤ n * i.1.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    obtain ⟨⟨s, L⟩, hsT, hL⟩ := i
    simp only at hl' ⊢
    apply hrε
    · -- first point ≤ T
      calc (l : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) ≤ ((n * L : ℕ) : ℝ≥0) * s / ((n * L : ℕ) : ℝ≥0) := by
            gcongr
        _ ≤ s := by
            rcases eq_or_ne ((n * L : ℕ) : ℝ≥0) 0 with h | h
            · simp [h]
            · rw [mul_div_assoc, mul_div_cancel₀ _ h]
        _ ≤ T := hsT
    · have hlL : l / L ≤ n := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hl')
      calc ((l / L : ℕ) : ℝ≥0) * s / n ≤ (n : ℝ≥0) * s / n := by gcongr
        _ ≤ s := by
            have : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn1.ne'
            rw [mul_div_assoc, mul_div_cancel₀ _ this]
        _ ≤ T := hsT
    · refine (grid_dist s n L l hn1 hL).trans_lt ?_
      have hnr : (T : ℝ) / r < n := hn0.trans (by exact_mod_cast (by omega : n0 < n))
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := (div_lt_iff₀ hr).mp hnr
      have : (s : ℝ) ≤ T := hsT
      have key : (s : ℝ) / n < r := by rw [div_lt_iff₀ hn']; nlinarith
      exact_mod_cast key
  -- choose the AM-GM parameter
  by_cases hΩ : Nonempty Ω
  swap
  · refine ⟨0, fun n _ L _ s _ => ?_⟩
    have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    simp [integral_of_isEmpty]; linarith
  obtain ⟨ω₀⟩ := hΩ
  have hC : 0 ≤ C := (abs_nonneg _).trans (hHC 0 ω₀)
  set lam : ℝ := 48 * C ^ 4 / η + 1 with hlam
  have hlam0 : 0 < lam := by positivity
  set η' : ℝ := η / (lam * (8 * C ^ 3 + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨n0, hn0⟩ := udct (P := P) δ hδm (2 * C) hδb hδ0 η' hη'0
  refine ⟨n0 + 1, fun n hn L hL s hs => ?_⟩
  have hn1 : 0 < n := by omega
  let i : ι := ⟨(s, L), hs, hL⟩
  have hb := uSum_refine_sq_le hN hNC hH hHC s n L hn1 hL (δ n i) (hδm n i)
    ⟨2 * C, hδb n i⟩ (fun l hl ω => Finset.le_sup' (fun l => osc n i l ω)
      (Finset.mem_range.mpr (by show l < n * L + 1; omega))) hlam0
  have hint : ∫ ω, |δ n i ω| ∂P ≤ η' := hn0 n (by omega) i
  have h4 : ∫ ω, δ n i ω ^ 4 ∂P ≤ 8 * C ^ 3 * η' := by
    have hδint : Integrable (δ n i) P := (Bdd.of_abs_le (hδb n i)).integrable' (hδm n i)
    calc ∫ ω, δ n i ω ^ 4 ∂P ≤ ∫ ω, 8 * C ^ 3 * |δ n i ω| ∂P := by
          refine integral_mono ?_ (hδint.abs.const_mul _) fun ω => ?_
          · exact ((Bdd.of_abs_le (hδb n i)).mul (Bdd.of_abs_le (hδb n i)) |>.mul
              ((Bdd.of_abs_le (hδb n i)).mul (Bdd.of_abs_le (hδb n i)))).integrable'
              (((hδm n i).mul (hδm n i)).mul ((hδm n i).mul (hδm n i))) |>.congr
              (ae_of_all _ fun ω => by ring)
          · have h0 := hδ0' n i ω
            have h1 : δ n i ω ≤ 2 * C := (le_abs_self _).trans (hδb n i ω)
            rw [abs_of_nonneg h0]
            have : δ n i ω ^ 3 ≤ (2 * C) ^ 3 := pow_le_pow_left₀ h0 h1 3
            nlinarith [pow_nonneg h0 3]
      _ = 8 * C ^ 3 * ∫ ω, |δ n i ω| ∂P := integral_const_mul _ _
      _ ≤ 8 * C ^ 3 * η' := by gcongr
  have e1 : lam / 2 * (8 * C ^ 3 * η') ≤ η / 2 := by
    rw [hη']
    have : 8 * C ^ 3 / (8 * C ^ 3 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc lam / 2 * (8 * C ^ 3 * (η / (lam * (8 * C ^ 3 + 1))))
        = η / 2 * (8 * C ^ 3 / (8 * C ^ 3 + 1)) := by field_simp
      _ ≤ η / 2 * 1 := by gcongr
      _ = η / 2 := by ring
  have e2 : 24 * C ^ 4 / lam ≤ η / 2 := by
    rw [div_le_iff₀ hlam0, hlam]
    have : η / 2 * (48 * C ^ 4 / η + 1) = 24 * C ^ 4 + η / 2 := by field_simp; ring
    rw [this]; linarith
  calc _ ≤ lam / 2 * ∫ ω, δ n i ω ^ 4 ∂P + 24 * C ^ 4 / lam := hb
    _ ≤ lam / 2 * (8 * C ^ 3 * η') + 24 * C ^ 4 / lam := by gcongr
    _ ≤ η := by linarith

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Fixed-grid Itô integral process on `[0, T]` with `K` cells. -/
noncomputable def gSum (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ range K, H ((k : ℝ≥0) * T / K) ω *
    (N (min (((k : ℝ≥0) + 1) * T / K) u) ω - N (min ((k : ℝ≥0) * T / K) u) ω)

lemma min_grid (T : ℝ≥0) (K a l : ℕ) :
    min ((a : ℝ≥0) * T / K) ((l : ℝ≥0) * T / K) = ((min a l : ℕ) : ℝ≥0) * T / K := by
  rcases le_total a l with h | h
  · rw [min_eq_left h, min_eq_left (monotone_grid T K h)]
  · rw [min_eq_right h, min_eq_right (monotone_grid T K h)]

/-- Evaluating the grid process at a point of a refined grid. -/
lemma gSum_eq_fine (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K M l : ℕ) (hK : 0 < K) (hM : 0 < M)
    (hl : l ≤ K * M) (ω : Ω) :
    gSum H N T K ((l : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω =
      ∑ j ∈ range l, H (((j / M : ℕ) : ℝ≥0) * T / K) ω *
        (N (((j : ℝ≥0) + 1) * T / ((K * M : ℕ) : ℝ≥0)) ω -
          N ((j : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω) := by
  set Y : ℕ → ℝ := fun j => N (((min j l : ℕ) : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω with hY
  have h1 : gSum H N T K ((l : ℝ≥0) * T / ((K * M : ℕ) : ℝ≥0)) ω =
      ∑ k ∈ range K, H ((k : ℝ≥0) * T / K) ω * (Y ((k + 1) * M) - Y (k * M)) := by
    unfold gSum
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hY]
    rw [← min_grid, ← min_grid, grid_coarse_eq T K M (k + 1) hK hM, grid_coarse_eq T K M k hK hM]
    push_cast; ring_nf
  rw [h1, sum_refine (fun k => H ((k : ℝ≥0) * T / K) ω) Y K M hM,
    ← Finset.sum_range_add_sum_Ico _ hl]
  have h2 : ∑ j ∈ Ico l (K * M), H (((j / M : ℕ) : ℝ≥0) * T / K) ω * (Y (j + 1) - Y j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := (Finset.mem_Ico.mp hj).1
    simp only [hY, min_eq_right hj', min_eq_right (by omega : l ≤ j + 1), sub_self, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [hY, min_eq_left hj'.le, min_eq_left (by omega : j + 1 ≤ l)]
  push_cast; ring_nf

/-- At the terminal time the grid process is the uniform-partition sum. -/
lemma gSum_terminal (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℕ) (hK : 0 < K) (ω : Ω) :
    gSum H N T K T ω = uSum H N T K ω := by
  have := gSum_eq_fine H N T K 1 K hK one_pos (by omega) ω
  simp only [mul_one, Nat.div_one] at this
  have hK' : (K : ℝ≥0) ≠ 0 := by exact_mod_cast hK.ne'
  rw [mul_div_assoc, mul_div_cancel₀ _ hK'] at this
  rw [this]
  unfold uSum
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring_nf

/-- At a coarse grid point `l T / K` the grid process is the uniform sum with `l` cells. -/
lemma gSum_grid_point (H N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K l : ℕ) (hK : 0 < K) (hl : l ≤ K)
    (hl0 : 0 < l) (ω : Ω) :
    gSum H N T K ((l : ℝ≥0) * T / K) ω = uSum H N ((l : ℝ≥0) * T / K) l ω := by
  have := gSum_eq_fine H N T K 1 l hK one_pos (by omega) ω
  simp only [mul_one, Nat.div_one] at this
  rw [this]
  unfold uSum
  have hl' : (l : ℝ≥0) ≠ 0 := by exact_mod_cast hl0.ne'
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ a : ℝ≥0, a * ((l : ℝ≥0) * T / K) / l = a * T / K := by
    intro a; field_simp
  rw [e, e]


lemma gSum_continuous {H N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous (fun t => N t ω))
    (T : ℝ≥0) (K : ℕ) (ω : Ω) : Continuous (fun u => gSum H N T K u ω) := by
  unfold gSum
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact ((hNc ω).comp (continuous_const.min continuous_id)).sub
    ((hNc ω).comp (continuous_const.min continuous_id))

lemma grid_le (T : ℝ≥0) (K k : ℕ) (hk : k ≤ K) : (k : ℝ≥0) * T / K ≤ T := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp
  · have hK : (K : ℝ≥0) ≠ 0 := by exact_mod_cast h.ne'
    calc (k : ℝ≥0) * T / K ≤ (K : ℝ≥0) * T / K := by gcongr
      _ = T := by rw [mul_div_assoc, mul_div_cancel₀ _ hK]

lemma gSum_of_le {H N : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (K : ℕ) {u : ℝ≥0} (hu : T ≤ u) (ω : Ω) :
    gSum H N T K u ω = gSum H N T K T ω := by
  unfold gSum
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h1 : ((k : ℝ≥0) + 1) * T / K ≤ T := by exact_mod_cast grid_le T K (k + 1) hk'
  have h2 : (k : ℝ≥0) * T / K ≤ T := grid_le T K k hk'.le
  rw [min_eq_left (h1.trans hu), min_eq_left (h2.trans hu), min_eq_left h1, min_eq_left h2]

lemma gSum_zero {H N : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (K : ℕ) (ω : Ω) : gSum H N T K 0 ω = 0 := by
  unfold gSum; simp

lemma uSum_zero_time {H N : ℝ≥0 → Ω → ℝ} (n : ℕ) (ω : Ω) : uSum H N 0 n ω = 0 := by
  unfold uSum; simp

lemma uSum_continuous_time {H N : ℝ≥0 → Ω → ℝ} (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hNc : ∀ ω, Continuous (fun t => N t ω)) (n : ℕ) (ω : Ω) :
    Continuous (fun s => uSum H N s n ω) := by
  unfold uSum
  refine continuous_finsetSum _ fun k _ => ?_
  have c1 : Continuous (fun s : ℝ≥0 => (k : ℝ≥0) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  have c2 : Continuous (fun s : ℝ≥0 => ((k : ℝ≥0) + 1) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  exact ((hHc ω).comp c1).mul (((hNc ω).comp c2).sub ((hNc ω).comp c1))

lemma gSum_stronglyMeasurable {ℱ : Filtration ℝ≥0 m0} {H N : ℝ≥0 → Ω → ℝ}
    (hH : StronglyAdapted ℱ H) (hN : StronglyAdapted ℱ N) (T : ℝ≥0) (K : ℕ) (u : ℝ≥0) :
    StronglyMeasurable[ℱ u] (gSum H N T K u) := by
  unfold gSum
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  by_cases hk : (k : ℝ≥0) * T / K ≤ u
  · refine ((hH _).mono (ℱ.mono hk)).mul (((hN _).mono (ℱ.mono (min_le_right _ _))).sub
      ((hN _).mono (ℱ.mono (min_le_right _ _))))
  · push Not at hk
    have h1 : min ((k : ℝ≥0) * T / K) u = u := min_eq_right hk.le
    have h2 : min (((k : ℝ≥0) + 1) * T / K) u = u := by
      apply min_eq_right
      refine hk.le.trans ?_
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    have : (fun ω => H ((k : ℝ≥0) * T / K) ω *
        (N (min (((k : ℝ≥0) + 1) * T / K) u) ω - N (min ((k : ℝ≥0) * T / K) u) ω)) =
        fun _ => 0 := by
      funext ω; rw [h1, h2, sub_self, mul_zero]
    rw [this]; exact stronglyMeasurable_const

/-- Dyadic approximation from below of a point of `[0, T]`. -/
lemma dyadic_approx (T s : ℝ≥0) (hT : 0 < T) (hs : s ≤ T) :
    ∃ l : ℕ → ℕ, (∀ j, l j ≤ 2 ^ j) ∧
      Tendsto (fun j => ((l j : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0)) atTop (𝓝 s) := by
  refine ⟨fun j => ⌊(2 ^ j : ℝ≥0) * s / T⌋₊, fun j => ?_, ?_⟩
  · apply Nat.floor_le_of_le
    calc (2 ^ j : ℝ≥0) * s / T ≤ (2 ^ j : ℝ≥0) * T / T := by gcongr
      _ = 2 ^ j := by rw [mul_div_assoc, div_self hT.ne', mul_one]
      _ = ((2 ^ j : ℕ) : ℝ≥0) := by push_cast; rfl
  · rw [← NNReal.tendsto_coe]
    have hT' : (0 : ℝ) < T := hT
    -- squeeze between s - T/2^j and s
    have hup : ∀ j, (((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0) : ℝ) ≤ s := by
      intro j
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      push_cast
      rw [div_le_iff₀ h2]
      have := Nat.floor_le (a := (2 ^ j : ℝ≥0) * s / T) (by positivity)
      have h' : ((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℝ≥0) : ℝ) ≤ (2 ^ j : ℝ) * s / T := by
        exact_mod_cast this
      push_cast at h'
      rw [le_div_iff₀ hT'] at h'
      linarith
    have hlo : ∀ j, (s : ℝ) - T / 2 ^ j ≤
        (((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℕ) : ℝ≥0) * T / ((2 ^ j : ℕ) : ℝ≥0) : ℝ) := by
      intro j
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      have := Nat.lt_floor_add_one ((2 ^ j : ℝ≥0) * s / T)
      have h' : (2 ^ j : ℝ) * s / T < ((⌊(2 ^ j : ℝ≥0) * s / T⌋₊ : ℝ≥0) : ℝ) + 1 := by
        exact_mod_cast this
      push_cast at h' ⊢
      rw [div_lt_iff₀ hT'] at h'
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo hup
    have : Tendsto (fun j : ℕ => (T : ℝ) / 2 ^ j) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [div_eq_mul_inv, inv_pow] using this.const_mul (T : ℝ)
    simpa using tendsto_const_nhds.sub this


lemma OrthoIncr.transform {P : Measure Ω} {𝒢 : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    (hO : OrthoIncr P 𝒢 Y) {D : ℕ → Ω → ℝ} (hD : StronglyAdapted 𝒢 D) (hDb : ∀ l, Bdd (D l)) :
    OrthoIncr P 𝒢 (fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) := by
  intro l W hW hWb
  have : ∀ ω, W ω * (∑ j ∈ range (l + 1), D j ω * (Y (j + 1) ω - Y j ω) -
      ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) = (W ω * D l ω) * (Y (l + 1) ω - Y l ω) := by
    intro ω; rw [Finset.sum_range_succ]; ring
  simp only [this]
  exact hO l _ (hW.mul (hD l)) (hWb.mul (hDb l))

lemma stronglyAdapted_transform {𝒢 : Filtration ℕ m0} {Y D : ℕ → Ω → ℝ}
    (hY : StronglyAdapted 𝒢 Y) (hD : StronglyAdapted 𝒢 D) :
    StronglyAdapted 𝒢 (fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω)) := by
  intro l
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact ((hD j).mono (𝒢.mono (by omega))).mul (((hY (j+1)).mono (𝒢.mono (by omega))).sub
    ((hY j).mono (𝒢.mono (by omega))))

lemma pow_two_mul_sub (a m : ℕ) (ha : a ≤ m) : 2 ^ a * 2 ^ (m - a) = 2 ^ m := by
  rw [← pow_add, Nat.add_sub_cancel' ha]

variable {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m0}

/-- Doob's inequality for the difference of two dyadic grid processes, on a finer grid. -/
theorem gSum_diff_maximal {N H : ℝ≥0 → Ω → ℝ} (hN : Martingale N ℱ P) {C : ℝ}
    (hNC : ∀ t ω, |N t ω| ≤ C) (hH : StronglyAdapted ℱ H) (hHC : ∀ t ω, |H t ω| ≤ C)
    (T : ℝ≥0) (a b m : ℕ) (ha : a ≤ m) (hb : b ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (ε ^ 2) * P {ω | ∃ l : ℕ, l ≤ 2 ^ m ∧ ε ≤
      |gSum H N T (2 ^ a) ((l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0)) ω -
        gSum H N T (2 ^ b) ((l : ℝ≥0) * T / ((2 ^ m : ℕ) : ℝ≥0)) ω|} ≤
      ENNReal.ofReal (∫ ω, (uSum H N T (2 ^ a) ω - uSum H N T (2 ^ b) ω) ^ 2 ∂P) := by
  set K : ℕ := 2 ^ m with hK
  set g : ℕ → ℝ≥0 := fun l => (l : ℝ≥0) * T / (K : ℝ≥0) with hg
  have hgm : Monotone g := monotone_grid T K
  set 𝒢 := gridFiltration ℱ g hgm
  set Y : ℕ → Ω → ℝ := fun l => N (g l) with hY
  have hO : OrthoIncr P 𝒢 Y := mart_orthoIncr_grid hN g hgm
  have hYa : StronglyAdapted 𝒢 Y := mart_stronglyAdapted_grid hN g hgm
  have hYb : ∀ l, Bdd (Y l) := fun l => ⟨C, fun ω => hNC _ ω⟩
  set Ma : ℕ := 2 ^ (m - a)
  set Mb : ℕ := 2 ^ (m - b)
  have hKa : 2 ^ a * Ma = K := pow_two_mul_sub a m ha
  have hKb : 2 ^ b * Mb = K := pow_two_mul_sub b m hb
  set D : ℕ → Ω → ℝ := fun j ω => H (((j / Ma : ℕ) : ℝ≥0) * T / ((2 ^ a : ℕ) : ℝ≥0)) ω -
    H (((j / Mb : ℕ) : ℝ≥0) * T / ((2 ^ b : ℕ) : ℝ≥0)) ω with hD
  have hcoarse : ∀ (c : ℕ) (Mc : ℕ), 0 < Mc → 2 ^ c * Mc = K → ∀ j,
      ((j / Mc : ℕ) : ℝ≥0) * T / ((2 ^ c : ℕ) : ℝ≥0) ≤ g j := by
    intro c Mc hMc hc j
    have := grid_coarse_eq T (2 ^ c) Mc (j / Mc) (by positivity) hMc
    rw [hc] at this
    rw [← this]
    exact hgm (Nat.div_mul_le_self j Mc)
  have hDa : StronglyAdapted 𝒢 D := fun j =>
    ((hH _).mono (ℱ.mono (hcoarse a Ma (by positivity) hKa j))).sub
      ((hH _).mono (ℱ.mono (hcoarse b Mb (by positivity) hKb j)))
  have hDb : ∀ j, Bdd (D j) := fun j => ⟨C + C, fun ω =>
    (abs_sub _ _).trans (add_le_add (hHC _ ω) (hHC _ ω))⟩
  set Z : ℕ → Ω → ℝ := fun l ω => ∑ j ∈ range l, D j ω * (Y (j + 1) ω - Y j ω) with hZ
  have hZO : OrthoIncr P 𝒢 Z := hO.transform hDa hDb
  have hZa : StronglyAdapted 𝒢 Z := stronglyAdapted_transform hYa hDa
  have hZb : ∀ l, Bdd (Z l) := fun l => Bdd.sum _ fun j _ => (hDb j).mul ((hYb (j+1)).sub (hYb j))
  -- identify Z with the difference of grid processes
  have hrep : ∀ l ≤ K, ∀ ω, Z l ω = gSum H N T (2 ^ a) ((l : ℝ≥0) * T / (K : ℝ≥0)) ω -
      gSum H N T (2 ^ b) ((l : ℝ≥0) * T / (K : ℝ≥0)) ω := by
    intro l hl ω
    have e1 := gSum_eq_fine H N T (2 ^ a) Ma l (by positivity) (by positivity) (by omega) ω
    have e2 := gSum_eq_fine H N T (2 ^ b) Mb l (by positivity) (by positivity) (by omega) ω
    rw [hKa] at e1; rw [hKb] at e2
    rw [e1, e2, hZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hD, hY, hg]
    push_cast
    ring
  have hmax := hZO.maximal_ineq hZa hZb K hε
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω => by simp [hZ]
  have hZK : ∀ ω, Z K ω = uSum H N T (2 ^ a) ω - uSum H N T (2 ^ b) ω := by
    intro ω
    rw [hrep K le_rfl ω]
    have hK0 : (K : ℝ≥0) ≠ 0 := by positivity
    rw [mul_div_assoc, mul_div_cancel₀ _ hK0, gSum_terminal _ _ _ _ (by positivity),
      gSum_terminal _ _ _ _ (by positivity)]
  simp only [hZ0, sub_zero, hZK] at hmax
  refine le_trans (le_of_eq ?_) hmax
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [hrep l hl ω]; exact h⟩
  · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rw [← hrep l hl ω]; exact h⟩

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

/-- Deterministic left Riemann–Stieltjes sum on the uniform partition of `[0, t]`. -/
noncomputable def rsSum (g v : ℝ≥0 → ℝ) (t : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, g ((k : ℝ≥0) * t / n) * (v (((k : ℝ≥0) + 1) * t / n) - v ((k : ℝ≥0) * t / n))

/-- Sums of absolute increments along a uniform partition are bounded by the variation. -/
lemma sum_abs_incr_le {v : ℝ≥0 → ℝ} {T : ℝ≥0} (hbv : BoundedVariationOn v (Set.Icc 0 T))
    (t : ℝ≥0) (ht : t ≤ T) (K : ℕ) :
    ∑ l ∈ range K, |v (((l : ℝ≥0) + 1) * t / K) - v ((l : ℝ≥0) * t / K)| ≤
      (eVariationOn v (Set.Icc 0 T)).toReal := by
  set u : ℕ → ℝ≥0 := fun l => ((min l K : ℕ) : ℝ≥0) * t / K with hu
  have hum : Monotone u := fun a b h => by
    simp only [hu]; gcongr
  have hus : ∀ l, u l ∈ Set.Icc (0 : ℝ≥0) T := fun l =>
    ⟨bot_le, (grid_le t K _ (min_le_right _ _)).trans ht⟩
  have h := eVariationOn.sum_le (f := v) (n := K) hum hus
  have e : ∀ l ∈ range K, edist (v (u (l + 1))) (v (u l)) =
      ENNReal.ofReal |v (((l : ℝ≥0) + 1) * t / K) - v ((l : ℝ≥0) * t / K)| := by
    intro l hl
    have hl' := Finset.mem_range.mp hl
    simp only [hu, min_eq_left hl'.le, min_eq_left (show l + 1 ≤ K by omega)]
    rw [edist_dist, Real.dist_eq]; push_cast; rfl
  rw [Finset.sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at h
  have hfin : eVariationOn v (Set.Icc 0 T) ≠ ⊤ := hbv
  calc _ = (ENNReal.ofReal (∑ l ∈ range K,
        |v (((l : ℝ≥0) + 1) * t / K) - v ((l : ℝ≥0) * t / K)|)).toReal := by
          rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    _ ≤ _ := ENNReal.toReal_mono hfin h


lemma rsSum_refine (g v : ℝ≥0 → ℝ) (t : ℝ≥0) (n L : ℕ) (hn : 0 < n) (hL : 0 < L) :
    rsSum g v t (n * L) - rsSum g v t n =
      ∑ l ∈ range (n * L), (g ((l : ℝ≥0) * t / ((n * L : ℕ) : ℝ≥0)) -
        g (((l / L : ℕ) : ℝ≥0) * t / n)) *
        (v (((l : ℝ≥0) + 1) * t / ((n * L : ℕ) : ℝ≥0)) - v ((l : ℝ≥0) * t / ((n * L : ℕ) : ℝ≥0))) := by
  set Y : ℕ → ℝ := fun l => v ((l : ℝ≥0) * t / ((n * L : ℕ) : ℝ≥0)) with hY
  have h1 : rsSum g v t n = ∑ k ∈ range n, g ((k : ℝ≥0) * t / n) * (Y ((k + 1) * L) - Y (k * L)) := by
    unfold rsSum
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hY]
    rw [grid_coarse_eq t n L (k + 1) hn hL, grid_coarse_eq t n L k hn hL]
    push_cast; ring_nf
  rw [h1, sum_refine (fun k => g ((k : ℝ≥0) * t / n)) Y n L hL]
  unfold rsSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [hY]
  push_cast
  ring

/-- Uniform Cauchy bound for Riemann–Stieltjes sums against a bounded-variation path. -/
lemma rs_refine_small {g v : ℝ≥0 → ℝ} (hg : Continuous g) {T : ℝ≥0}
    (hbv : BoundedVariationOn v (Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n0, 0 < n0 ∧ ∀ n ≥ n0, ∀ L, 0 < L → ∀ t ≤ T,
      |rsSum g v t (n * L) - rsSum g v t n| ≤ ε * (eVariationOn v (Set.Icc 0 T)).toReal := by
  obtain ⟨r, hr, hrε⟩ := exists_uc hg T hε
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((T : ℝ) / r)
  refine ⟨n0 + 1, Nat.succ_pos _, fun n hn L hL t ht => ?_⟩
  have hn1 : 0 < n := by omega
  rw [rsSum_refine g v t n L hn1 hL]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ l ∈ range (n * L), |(g ((l : ℝ≥0) * t / ((n * L : ℕ) : ℝ≥0)) -
        g (((l / L : ℕ) : ℝ≥0) * t / n)) *
        (v (((l : ℝ≥0) + 1) * t / ((n * L : ℕ) : ℝ≥0)) - v ((l : ℝ≥0) * t / ((n * L : ℕ) : ℝ≥0)))| ≤
      ε * |v (((l : ℝ≥0) + 1) * t / ((n * L : ℕ) : ℝ≥0)) - v ((l : ℝ≥0) * t / ((n * L : ℕ) : ℝ≥0))| := by
    intro l hl
    have hl' := Finset.mem_range.mp hl
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    apply hrε
    · exact (grid_le t _ l hl'.le).trans ht
    · have hlL : l / L ≤ n := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hl'.le)
      exact (grid_le t n _ hlL).trans ht
    · refine (grid_dist t n L l hn1 hL).trans_lt ?_
      have hnr : (T : ℝ) / r < n := hn0.trans (by exact_mod_cast (by omega : n0 < n))
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := (div_lt_iff₀ hr).mp hnr
      have : (t : ℝ) ≤ T := ht
      have key : (t : ℝ) / n < r := by rw [div_lt_iff₀ hn']; nlinarith
      exact_mod_cast key
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  have := sum_abs_incr_le hbv t ht (n * L)
  convert this using 2


lemma rsSum_continuous {g v : ℝ≥0 → ℝ} (hg : Continuous g) (hv : Continuous v) (n : ℕ) :
    Continuous (fun t => rsSum g v t n) := by
  unfold rsSum
  refine continuous_finsetSum _ fun k _ => ?_
  have c1 : Continuous (fun s : ℝ≥0 => (k : ℝ≥0) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  have c2 : Continuous (fun s : ℝ≥0 => ((k : ℝ≥0) + 1) * s / n) :=
    (continuous_const.mul continuous_id).div_const _
  exact (hg.comp c1).mul ((hv.comp c2).sub (hv.comp c1))

/-- **Riemann–Stieltjes integral** of a continuous integrand against a continuous path of
locally bounded variation: left dyadic sums converge, and the limit is continuous in time. -/
theorem exists_rs {g v : ℝ≥0 → ℝ} (hg : Continuous g) (hv : Continuous v)
    (hbv : ∀ T, BoundedVariationOn v (Set.Icc 0 T)) :
    ∃ K : ℝ≥0 → ℝ, Continuous K ∧ ∀ t, Tendsto (fun n => rsSum g v t (2 ^ n)) atTop (𝓝 (K t)) := by
  -- uniform dyadic Cauchy bound
  have hU : ∀ T : ℝ≥0, ∀ ε > 0, ∃ b0, ∀ b ≥ b0, ∀ a ≥ b, ∀ t ≤ T,
      |rsSum g v t (2 ^ a) - rsSum g v t (2 ^ b)| ≤ ε := by
    intro T ε hε
    set V := (eVariationOn v (Set.Icc 0 T)).toReal with hV
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    obtain ⟨n0, hn0, h⟩ := rs_refine_small hg (hbv T) (ε := ε / (V + 1)) (by positivity)
    refine ⟨n0, fun b hb a hab t ht => ?_⟩
    have hb2 : n0 ≤ 2 ^ b := hb.trans (Nat.lt_two_pow_self).le
    have e : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [e]
    refine (h (2 ^ b) hb2 (2 ^ (a - b)) (by positivity) t ht).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hcauchy : ∀ t, CauchySeq (fun n => rsSum g v t (2 ^ n)) := by
    intro t
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨b0, hb0⟩ := hU t (ε / 2) (by positivity)
    refine ⟨b0, fun a ha => ?_⟩
    rw [Real.dist_eq]
    exact (hb0 b0 le_rfl a ha t le_rfl).trans_lt (by linarith)
  choose K hK using fun t => cauchySeq_tendsto_of_complete (hcauchy t)
  refine ⟨K, ?_, hK⟩
  rw [continuous_iff_continuousAt]
  intro t0
  set T := t0 + 1
  have hTU : TendstoUniformlyOn (fun n t => rsSum g v t (2 ^ n)) K atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨b0, hb0⟩ := hU T (ε / 2) (by positivity)
    refine eventually_atTop.mpr ⟨b0, fun b hb t ht => ?_⟩
    have hlim : Tendsto (fun a => |rsSum g v t (2 ^ a) - rsSum g v t (2 ^ b)|) atTop
        (𝓝 |K t - rsSum g v t (2 ^ b)|) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp (hK t)
    have := le_of_tendsto hlim (eventually_atTop.mpr ⟨b, fun a ha => hb0 b hb a ha t ht.2⟩)
    rw [Real.dist_eq]
    linarith
  have hcon : ContinuousOn K (Set.Icc 0 T) :=
    hTU.continuousOn (Eventually.of_forall (f := atTop) fun n =>
      (rsSum_continuous hg hv (2 ^ n)).continuousOn).frequently
  have hmem : Set.Icc (0 : ℝ≥0) T ∈ 𝓝 t0 := by
    have : Set.Icc (0 : ℝ≥0) T = Set.Iic T := by ext x; simp
    rw [this]; exact Iic_mem_nhds (lt_add_one t0)
  exact hcon.continuousAt hmem

end EthierKurtz.ItoAux


open Filter Finset
open scoped Topology

namespace EthierKurtz.ItoAux

/-- Mean value inequality on a segment of the real line. -/
lemma mvi {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ u ∈ Set.Icc a b, HasDerivAt φ (φ' u) u) {C : ℝ}
    (hC : ∀ u ∈ Set.Icc a b, |φ' u| ≤ C) : |φ b - φ a| ≤ C * (b - a) := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (f' := φ')
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun u hu => by
      simpa [Real.norm_eq_abs] using hC u (Set.Ico_subset_Icc_self hu)) b ⟨hab, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

variable {d : ℕ}

/-- Shifted two-coordinate update. -/
noncomputable def P2 (x : Fin d → ℝ) (i j : Fin d) (a b : ℝ) : Fin d → ℝ :=
  Function.update (Function.update x i (x i + a)) j (x j + b)

lemma P2_j (x : Fin d → ℝ) {i j : Fin d} (a b : ℝ) : P2 x i j a b j = x j + b := by
  simp [P2]

lemma P2_i (x : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) (a b : ℝ) : P2 x i j a b i = x i + a := by
  simp [P2, Function.update_of_ne hij]

lemma update_P2_j (x : Fin d → ℝ) (i j : Fin d) (a b r : ℝ) :
    Function.update (P2 x i j a b) j r = P2 x i j a (r - x j) := by
  simp [P2, Function.update_idem]

lemma update_P2_i (x : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) (a b r : ℝ) :
    Function.update (P2 x i j a b) i r = P2 x i j (r - x i) b := by
  simp only [P2]
  rw [Function.update_comm hij.symm, Function.update_idem]
  simp only [add_sub_cancel]

lemma dist_P2_le (x : Fin d → ℝ) (i j : Fin d) (a b : ℝ) :
    dist (P2 x i j a b) x ≤ max |a| |b| := by
  rw [dist_pi_le_iff (le_max_of_le_left (abs_nonneg a))]
  intro k
  simp only [P2, Function.update_apply, Real.dist_eq]
  split_ifs with h1 h2
  · subst h1; simp
  · subst h2; simp
  · simp

/-- **Symmetry of second partial derivatives** (Clairaut–Schwarz) for a function on
`Fin d → ℝ` with coordinatewise first and second derivatives, the latter continuous. -/
theorem fxx_symm {F : (Fin d → ℝ) → ℝ} {Fx : (Fin d → ℝ) → Fin d → ℝ}
    {Fxx : (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hdx : ∀ x i, HasDerivAt (fun r => F (Function.update x i r)) (Fx x i) (x i))
    (hdxx : ∀ x i j, HasDerivAt (fun r => Fx (Function.update x j r) i) (Fxx x i j) (x j))
    (hc : ∀ i j, Continuous (fun x => Fxx x i j)) (x : Fin d → ℝ) (i j : Fin d) :
    Fxx x i j = Fxx x j i := by
  rcases eq_or_ne i j with hij | hij
  · rw [hij]
  -- derivatives along P2
  have dB : ∀ a b, HasDerivAt (fun b => F (P2 x i j a b)) (Fx (P2 x i j a b) j) b := by
    intro a b
    have h := hdx (P2 x i j a b) j
    rw [P2_j] at h
    have h2 := h.comp b ((hasDerivAt_id b).const_add (x j))
    simp only [Function.comp_def, update_P2_j, add_sub_cancel_left, mul_one] at h2
    exact h2
  have dA : ∀ a b, HasDerivAt (fun a => F (P2 x i j a b)) (Fx (P2 x i j a b) i) a := by
    intro a b
    have h := hdx (P2 x i j a b) i
    rw [P2_i x hij] at h
    have h2 := h.comp a ((hasDerivAt_id a).const_add (x i))
    simp only [Function.comp_def, update_P2_i x hij, add_sub_cancel_left, mul_one] at h2
    exact h2
  have dAj : ∀ a b, HasDerivAt (fun a => Fx (P2 x i j a b) j) (Fxx (P2 x i j a b) j i) a := by
    intro a b
    have h := hdxx (P2 x i j a b) j i
    rw [P2_i x hij] at h
    have h2 := h.comp a ((hasDerivAt_id a).const_add (x i))
    simp only [Function.comp_def, update_P2_i x hij, add_sub_cancel_left, mul_one] at h2
    exact h2
  have dBi : ∀ a b, HasDerivAt (fun b => Fx (P2 x i j a b) i) (Fxx (P2 x i j a b) i j) b := by
    intro a b
    have h := hdxx (P2 x i j a b) i j
    rw [P2_j] at h
    have h2 := h.comp b ((hasDerivAt_id b).const_add (x j))
    simp only [Function.comp_def, update_P2_j, add_sub_cancel_left, mul_one] at h2
    exact h2
  set c := Fxx x j i
  set c' := Fxx x i j
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuous_iff.mp (hc j i) x (ε / 2) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.mp (hc i j) x (ε / 2) (by positivity)
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hδc : ∀ y, dist y x < δ → |Fxx y j i - c| ≤ ε / 2 ∧ |Fxx y i j - c'| ≤ ε / 2 := by
    intro y hy
    have a1 := h1 y (lt_of_lt_of_le hy (min_le_left _ _))
    have a2 := h2 y (lt_of_lt_of_le hy (min_le_right _ _))
    rw [Real.dist_eq] at a1 a2
    exact ⟨a1.le, a2.le⟩
  set h := δ / 2 with hhdef
  have hh : 0 < h := by positivity
  have hin : ∀ a b, a ∈ Set.Icc 0 h → b ∈ Set.Icc 0 h → dist (P2 x i j a b) x < δ := by
    intro a b ha hb
    refine (dist_P2_le x i j a b).trans_lt ?_
    rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
    exact max_lt (by linarith [ha.2]) (by linarith [hb.2])
  set D := F (P2 x i j h h) - F (P2 x i j h 0) - F (P2 x i j 0 h) + F (P2 x i j 0 0) with hD
  -- expansion via c
  have hA : ∀ b ∈ Set.Icc 0 h,
      |(Fx (P2 x i j h b) j - Fx (P2 x i j 0 b) j) - h * c| ≤ ε / 2 * h := by
    intro b hb
    have := mvi (φ := fun a => Fx (P2 x i j a b) j - a * c)
      (φ' := fun a => Fxx (P2 x i j a b) j i - c) hh.le
      (fun a _ => by
        have := (dAj a b).sub ((hasDerivAt_id a).mul_const c)
        simp only [one_mul] at this; exact this)
      (fun a ha => (hδc _ (hin a b ha hb)).1)
    simp only [zero_mul, sub_zero, sub_zero] at this
    convert this using 2; ring
  have hB : |D - h ^ 2 * c| ≤ ε / 2 * h * h := by
    have := mvi (φ := fun b => F (P2 x i j h b) - F (P2 x i j 0 b) - b * (h * c))
      (φ' := fun b => (Fx (P2 x i j h b) j - Fx (P2 x i j 0 b) j) - h * c) hh.le
      (fun b _ => by
        have := ((dB h b).sub (dB 0 b)).sub ((hasDerivAt_id b).mul_const (h * c))
        simp only [one_mul] at this; exact this)
      (fun b hb => hA b hb)
    convert this using 2
    · simp only [hD]; ring
    · ring
  -- expansion via c'
  have hA' : ∀ a ∈ Set.Icc 0 h,
      |(Fx (P2 x i j a h) i - Fx (P2 x i j a 0) i) - h * c'| ≤ ε / 2 * h := by
    intro a ha
    have := mvi (φ := fun b => Fx (P2 x i j a b) i - b * c')
      (φ' := fun b => Fxx (P2 x i j a b) i j - c') hh.le
      (fun b _ => by
        have := (dBi a b).sub ((hasDerivAt_id b).mul_const c')
        simp only [one_mul] at this; exact this)
      (fun b hb => (hδc _ (hin a b ha hb)).2)
    simp only [zero_mul, sub_zero] at this
    convert this using 2; ring
  have hB' : |D - h ^ 2 * c'| ≤ ε / 2 * h * h := by
    have := mvi (φ := fun a => F (P2 x i j a h) - F (P2 x i j a 0) - a * (h * c'))
      (φ' := fun a => (Fx (P2 x i j a h) i - Fx (P2 x i j a 0) i) - h * c') hh.le
      (fun a _ => by
        have := ((dA a h).sub (dA a 0)).sub ((hasDerivAt_id a).mul_const (h * c'))
        simp only [one_mul] at this; exact this)
      (fun a ha => hA' a ha)
    convert this using 2
    · simp only [hD]; ring
    · ring
  have hsum : h ^ 2 * |c' - c| ≤ h ^ 2 * ε := by
    have e : h ^ 2 * |c' - c| = |(D - h ^ 2 * c) - (D - h ^ 2 * c')| := by
      rw [show (D - h ^ 2 * c) - (D - h ^ 2 * c') = h ^ 2 * (c' - c) by ring, abs_mul,
        abs_of_nonneg (sq_nonneg h)]
    rw [e]
    refine (abs_sub _ _).trans ?_
    nlinarith [hB, hB']
  exact le_of_mul_le_mul_left hsum (by positivity)

end EthierKurtz.ItoAux


open Filter Finset
open scoped Topology

namespace EthierKurtz.ItoAux

/-- Mean value inequality on an unordered segment. -/
lemma mvi' {φ φ' : ℝ → ℝ} {a b : ℝ} (hd : ∀ u ∈ Set.uIcc a b, HasDerivAt φ (φ' u) u) {C : ℝ}
    (hC : ∀ u ∈ Set.uIcc a b, |φ' u| ≤ C) : |φ b - φ a| ≤ C * |b - a| := by
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab] at hd hC
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mvi hab hd hC
  · rw [Set.uIcc_of_ge hab] at hd hC
    have h := mvi hab hd hC
    rw [abs_sub_comm (φ b) (φ a), abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h

variable {d : ℕ}

/-- Coordinatewise path from `y` to `z`: the first `m` coordinates already updated. -/
def wpath (y z : Fin d → ℝ) (m : ℕ) : Fin d → ℝ := fun i => if (i : ℕ) < m then z i else y i

lemma wpath_zero (y z : Fin d → ℝ) : wpath y z 0 = y := by funext i; simp [wpath]

lemma wpath_d (y z : Fin d → ℝ) : wpath y z d = z := by funext i; simp [wpath, i.2]

lemma wpath_succ (y z : Fin d → ℝ) (k : Fin d) :
    wpath y z ((k : ℕ) + 1) = Function.update (wpath y z k) k (z k) := by
  funext i
  by_cases hik : i = k
  · subst hik; simp [wpath]
  · have hne : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    simp only [wpath, Function.update_of_ne hik]
    by_cases h : (i : ℕ) < k
    · simp [h, show (i : ℕ) < k + 1 by omega]
    · simp [h, show ¬ (i : ℕ) < k + 1 by omega]

lemma wpath_self (y z : Fin d → ℝ) (k : Fin d) : wpath y z k k = y k := by simp [wpath]

lemma wpath_box (y z : Fin d → ℝ) (m : ℕ) (i : Fin d) : wpath y z m i ∈ Set.uIcc (y i) (z i) := by
  simp only [wpath]; split_ifs
  · exact Set.right_mem_uIcc
  · exact Set.left_mem_uIcc

lemma update_box {y z p : Fin d → ℝ} (hp : ∀ i, p i ∈ Set.uIcc (y i) (z i)) (k : Fin d) {r : ℝ}
    (hr : r ∈ Set.uIcc (y k) (z k)) (i : Fin d) :
    Function.update p k r i ∈ Set.uIcc (y i) (z i) := by
  simp only [Function.update_apply]; split_ifs with h
  · subst h; exact hr
  · exact hp i


section steps

variable {F : (Fin d → ℝ) → ℝ} {Fx : (Fin d → ℝ) → Fin d → ℝ}
  {Fxx : (Fin d → ℝ) → Fin d → Fin d → ℝ}
  (hdx : ∀ x i, HasDerivAt (fun r => F (Function.update x i r)) (Fx x i) (x i))
  (hdxx : ∀ x i j, HasDerivAt (fun r => Fx (Function.update x j r) i) (Fxx x i j) (x j))

include hdx in
lemma hasDerivAt_update_F (p : Fin d → ℝ) (k : Fin d) (r : ℝ) :
    HasDerivAt (fun r => F (Function.update p k r)) (Fx (Function.update p k r) k) r := by
  have h := hdx (Function.update p k r) k
  simp only [Function.update_idem, Function.update_self] at h
  exact h

include hdxx in
lemma hasDerivAt_update_Fx (p : Fin d → ℝ) (k j : Fin d) (r : ℝ) :
    HasDerivAt (fun r => Fx (Function.update p j r) k) (Fxx (Function.update p j r) k j) r := by
  have h := hdxx (Function.update p j r) k j
  simp only [Function.update_idem, Function.update_self] at h
  exact h

include hdxx in
/-- First-order step for `Fx` in one coordinate. -/
lemma step_Fx (p : Fin d → ℝ) (k j : Fin d) (a b : ℝ) (hpa : p j = a) {ε : ℝ}
    (hb : ∀ r ∈ Set.uIcc a b, |Fxx (Function.update p j r) k j - Fxx p k j| ≤ ε) :
    |Fx (Function.update p j b) k - Fx p k - Fxx p k j * (b - a)| ≤ ε * |b - a| := by
  have h := mvi' (φ := fun r => Fx (Function.update p j r) k - Fxx p k j * r)
    (φ' := fun r => Fxx (Function.update p j r) k j - Fxx p k j) (a := a) (b := b)
    (fun r _ => by
      have := (hasDerivAt_update_Fx hdxx p k j r).sub ((hasDerivAt_id r).const_mul (Fxx p k j))
      simp only [mul_one] at this; exact this) hb
  have hp : Function.update p j a = p := by rw [← hpa]; exact Function.update_eq_self j p
  simp only [hp] at h
  convert h using 2; ring

include hdx hdxx in
/-- Second-order step for `F` in one coordinate. -/
lemma step_F (p : Fin d → ℝ) (k : Fin d) (a b : ℝ) (hpa : p k = a) {ε : ℝ}
    (hb : ∀ r ∈ Set.uIcc a b, |Fxx (Function.update p k r) k k - Fxx p k k| ≤ ε) :
    |F (Function.update p k b) - F p - Fx p k * (b - a) - (1 / 2) * Fxx p k k * (b - a) ^ 2| ≤
      ε * |b - a| * |b - a| := by
  have hp : Function.update p k a = p := by rw [← hpa]; exact Function.update_eq_self k p
  have hder : ∀ r ∈ Set.uIcc a b, |Fx (Function.update p k r) k - Fx p k - Fxx p k k * (r - a)| ≤
      ε * |b - a| := by
    intro r hr
    have hsub : Set.uIcc a r ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc_left hr
    have h1 := step_Fx hdxx p k k a r hpa (fun r' hr' => hb r' (hsub hr'))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hb a Set.left_mem_uIcc)))
    exact Set.abs_sub_left_of_mem_uIcc hr
  have h := mvi' (φ := fun r => F (Function.update p k r) - Fx p k * r -
      (1 / 2) * Fxx p k k * (r - a) ^ 2)
    (φ' := fun r => Fx (Function.update p k r) k - Fx p k - Fxx p k k * (r - a)) (a := a) (b := b)
    (fun r _ => by
      have h1 := hasDerivAt_update_F hdx p k r
      have h2 := (hasDerivAt_id r).const_mul (Fx p k)
      have h3 := (((hasDerivAt_id r).sub_const a).pow 2).const_mul ((1 / 2) * Fxx p k k)
      exact ((h1.sub h2).sub h3).congr_deriv (by simp; ring)) hder
  simp only [hp, sub_self] at h
  convert h using 2
  ring

end steps


lemma sym_sum (a : Fin d → Fin d → ℝ) (ha : ∀ i j, a i j = a j i) :
    ∑ i, ∑ j, a i j = 2 * ∑ i, ∑ j, (if j < i then a i j else 0) + ∑ i, a i i := by
  have hpt : ∀ i j, a i j = (if j < i then a i j else 0) + (if j = i then a i j else 0) +
      (if i < j then a i j else 0) := by
    intro i j
    rcases lt_trichotomy j i with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have e1 : ∑ i, ∑ j, a i j = ∑ i, ∑ j, (if j < i then a i j else 0) +
      ∑ i, ∑ j, (if j = i then a i j else 0) + ∑ i, ∑ j, (if i < j then a i j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hpt i j
  have e2 : ∑ i, ∑ j, (if j = i then a i j else 0) = ∑ i, a i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have e3 : ∑ i, ∑ j, (if i < j then a i j else 0) = ∑ i, ∑ j, (if j < i then a i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha]
  rw [e1, e2, e3]; ring

lemma sum_fin_lt_eq_range (k : Fin d) (G : Fin d → ℝ) :
    ∑ j : Fin d, (if j < k then G j else 0) =
      ∑ m ∈ range k, (if h : m < d then G ⟨m, h⟩ else 0) := by
  have h1 := Fin.sum_univ_eq_sum_range
    (fun m => if h : m < d then (if m < (k : ℕ) then G ⟨m, h⟩ else 0) else 0) d
  have h2 : ∀ j : Fin d, (if j < k then G j else 0) =
      (fun m => if h : m < d then (if m < (k : ℕ) then G ⟨m, h⟩ else 0) else 0) (j : ℕ) := by
    intro j
    simp only [j.2, dite_true]
    rfl
  rw [Finset.sum_congr rfl fun j _ => h2 j, h1,
    ← Finset.sum_range_add_sum_Ico _ (show (k : ℕ) ≤ d from k.2.le)]
  have h3 : ∑ m ∈ Ico (k : ℕ) d,
      (if h : m < d then (if m < (k : ℕ) then G ⟨m, h⟩ else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      have := (Finset.mem_Ico.mp hm).1
      simp [show ¬ m < (k : ℕ) by omega]
  rw [h3, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := Finset.mem_range.mp hm
  simp [this, show m < d by omega]


/-- **Second-order Taylor expansion with a box modulus**: if the Hessian varies by at most `ε`
on the coordinate box spanned by `y` and `z`, the second-order Taylor remainder is at most
`6 ε (∑ |zᵢ - yᵢ|)²`. -/
theorem taylor_box {F : (Fin d → ℝ) → ℝ} {Fx : (Fin d → ℝ) → Fin d → ℝ}
    {Fxx : (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hdx : ∀ x i, HasDerivAt (fun r => F (Function.update x i r)) (Fx x i) (x i))
    (hdxx : ∀ x i j, HasDerivAt (fun r => Fx (Function.update x j r) i) (Fxx x i j) (x j))
    (hsymm : ∀ x i j, Fxx x i j = Fxx x j i) (y z : Fin d → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbox : ∀ q : Fin d → ℝ, (∀ i, q i ∈ Set.uIcc (y i) (z i)) → ∀ i j,
      |Fxx q i j - Fxx y i j| ≤ ε) :
    |F z - F y - ∑ i, Fx y i * (z i - y i) -
      (1 / 2) * ∑ i, ∑ j, Fxx y i j * (z i - y i) * (z j - y j)| ≤
      6 * ε * (∑ i, |z i - y i|) ^ 2 := by
  set h : Fin d → ℝ := fun i => z i - y i with hh
  set H := ∑ i, |h i| with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hhH : ∀ i, |h i| ≤ H := fun i =>
    Finset.single_le_sum (f := fun i => |h i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  set w := wpath y z with hw
  have hwbox : ∀ m, ∀ i, w m i ∈ Set.uIcc (y i) (z i) := fun m i => wpath_box y z m i
  have h2ε : ∀ q q' : Fin d → ℝ, (∀ i, q i ∈ Set.uIcc (y i) (z i)) →
      (∀ i, q' i ∈ Set.uIcc (y i) (z i)) → ∀ i j, |Fxx q i j - Fxx q' i j| ≤ 2 * ε := by
    intro q q' hq hq' i j
    have a1 := hbox q hq i j; have a2 := hbox q' hq' i j
    calc |Fxx q i j - Fxx q' i j| = |(Fxx q i j - Fxx y i j) - (Fxx q' i j - Fxx y i j)| := by
          ring_nf
      _ ≤ ε + ε := (abs_sub _ _).trans (add_le_add a1 a2)
      _ = 2 * ε := by ring
  -- (1) telescoping
  have htel : F z - F y = ∑ k : Fin d, (F (w ((k : ℕ) + 1)) - F (w k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => F (w (m + 1)) - F (w m)) d,
      Finset.sum_range_sub (fun m => F (w m)) d, hw, wpath_d, wpath_zero]
  -- (2) second-order step
  have hstep : ∀ k : Fin d, |F (w ((k : ℕ) + 1)) - F (w k) - Fx (w k) k * h k -
      (1 / 2) * Fxx (w k) k k * h k ^ 2| ≤ 2 * ε * |h k| * |h k| := by
    intro k
    rw [show w ((k : ℕ) + 1) = Function.update (w k) k (z k) from wpath_succ y z k]
    exact step_F hdx hdxx (w k) k (y k) (z k) (wpath_self y z k) (fun r hr =>
      h2ε _ _ (update_box (hwbox k) k hr) (hwbox k) k k)
  -- (3) first-order coefficient
  have hcoef : ∀ k : Fin d, |Fx (w k) k - Fx y k -
      ∑ j : Fin d, (if j < k then Fxx y k j * h j else 0)| ≤ 3 * ε * H := by
    intro k
    rw [sum_fin_lt_eq_range]
    have htelk : Fx (w k) k - Fx y k = ∑ m ∈ range k, (Fx (w (m + 1)) k - Fx (w m) k) := by
      rw [Finset.sum_range_sub (fun m => Fx (w m) k) k, hw, wpath_zero]
    rw [htelk, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ m ∈ range k, |Fx (w (m + 1)) k - Fx (w m) k -
        (if hm : m < d then Fxx y k ⟨m, hm⟩ * h ⟨m, hm⟩ else 0)| ≤
          3 * ε * (if hm : m < d then |h ⟨m, hm⟩| else 0) := by
      intro m hm
      have hmd : m < d := (Finset.mem_range.mp hm).trans k.2
      simp only [hmd, dite_true]
      set jm : Fin d := ⟨m, hmd⟩
      have hwm : w (m + 1) = Function.update (w m) jm (z jm) := wpath_succ y z jm
      rw [hwm]
      have s1 := step_Fx hdxx (w m) k jm (y jm) (z jm) (wpath_self y z jm) (fun r hr =>
        h2ε _ _ (update_box (hwbox m) jm hr) (hwbox m) k jm)
      have s2 := hbox (w m) (hwbox m) k jm
      calc |Fx (Function.update (w m) jm (z jm)) k - Fx (w m) k - Fxx y k jm * h jm|
          = |(Fx (Function.update (w m) jm (z jm)) k - Fx (w m) k - Fxx (w m) k jm * (z jm - y jm))
              + (Fxx (w m) k jm - Fxx y k jm) * h jm| := by simp only [hh]; ring_nf
        _ ≤ 2 * ε * |z jm - y jm| + ε * |h jm| := by
            refine (abs_add_le _ _).trans (add_le_add s1 ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right s2 (abs_nonneg _)
        _ = 3 * ε * |h jm| := by simp only [hh]; ring
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_fin_lt_eq_range k (fun j => |h j|)]
    exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp [abs_nonneg]
  -- (4) Hessian at path points
  have hd3 : ∀ k : Fin d, |Fxx (w k) k k - Fxx y k k| ≤ ε := fun k => hbox (w k) (hwbox k) k k
  -- (5) algebraic representation of the remainder
  set S : Fin d → ℝ := fun k => ∑ j : Fin d, (if j < k then Fxx y k j * h j else 0) with hSdef
  have hsym := sym_sum (fun i j => Fxx y i j * h i * h j) (fun i j => by rw [hsymm y i j]; ring)
  have hS : ∀ k, S k * h k = ∑ j : Fin d, (if j < k then Fxx y k j * h k * h j else 0) := by
    intro k; simp only [hSdef]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have key : F z - F y - ∑ i, Fx y i * h i - (1 / 2) * ∑ i, ∑ j, Fxx y i j * h i * h j =
      ∑ k : Fin d, ((Fx (w k) k - Fx y k - S k) * h k + (1 / 2) * (Fxx (w k) k k - Fxx y k k) *
        h k ^ 2 + (F (w ((k : ℕ) + 1)) - F (w k) - Fx (w k) k * h k -
          (1 / 2) * Fxx (w k) k k * h k ^ 2)) := by
    have e1 : ∀ k : Fin d, ((Fx (w k) k - Fx y k - S k) * h k + (1 / 2) * (Fxx (w k) k k -
        Fxx y k k) * h k ^ 2 + (F (w ((k : ℕ) + 1)) - F (w k) - Fx (w k) k * h k -
          (1 / 2) * Fxx (w k) k k * h k ^ 2)) =
        (F (w ((k : ℕ) + 1)) - F (w k)) - Fx y k * h k - S k * h k -
          (1 / 2) * (Fxx y k k * h k * h k) := by intro k; ring
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, htel, hsym]
    simp only [hS]
    ring
  -- (6) bound
  have hsq : ∑ k : Fin d, h k ^ 2 ≤ H ^ 2 := by
    calc ∑ k : Fin d, h k ^ 2 ≤ ∑ k : Fin d, |h k| * H := Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]; rw [sq]; exact mul_le_mul_of_nonneg_left (hhH k) (abs_nonneg _)
      _ = H ^ 2 := by rw [← Finset.sum_mul, ← hH]; ring
  have hT : |F z - F y - ∑ i, Fx y i * h i - (1 / 2) * ∑ i, ∑ j, Fxx y i j * h i * h j| ≤
      6 * ε * H ^ 2 := by
    rw [key]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin d, |(Fx (w k) k - Fx y k - S k) * h k + (1 / 2) * (Fxx (w k) k k - Fxx y k k) *
          h k ^ 2 + (F (w ((k : ℕ) + 1)) - F (w k) - Fx (w k) k * h k -
            (1 / 2) * Fxx (w k) k k * h k ^ 2)|
        ≤ ∑ k : Fin d, (3 * ε * H * |h k| + (1 / 2) * ε * h k ^ 2 + 2 * ε * h k ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcoef k) (abs_nonneg _)
          · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h k))]
            have := hd3 k
            have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
            rw [h12]
            nlinarith [sq_nonneg (h k)]
          · have := hstep k
            have : |h k| * |h k| = h k ^ 2 := by rw [← sq, sq_abs]
            nlinarith
      _ = 3 * ε * H * H + (5 / 2) * ε * ∑ k : Fin d, h k ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← hH]; ring
      _ ≤ 3 * ε * H * H + (5 / 2) * ε * H ^ 2 := by gcongr
      _ ≤ 6 * ε * H ^ 2 := by nlinarith [sq_nonneg H]
  have e2 : ∑ i, ∑ j, Fxx y i j * (z i - y i) * (z j - y j) = ∑ i, ∑ j, Fxx y i j * h i * h j :=
    rfl
  rw [e2]
  exact hT

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {d : ℕ}

/-- Fundamental theorem of calculus in time for the one-sided time derivative. -/
lemma ftc_time {f ft : ℝ≥0 → (Fin d → ℝ) → ℝ}
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x) (ft t x) (Set.Ici 0) t.val)
    (y : Fin d → ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    f b y - f a y = ∫ s in (a : ℝ)..(b : ℝ), ft s.toNNReal y := by
  have hc : Continuous (fun s : ℝ => f s.toNNReal y) :=
    hf.comp (continuous_real_toNNReal.prodMk continuous_const)
  have hc' : Continuous (fun s : ℝ => ft s.toNNReal y) :=
    hft.comp (continuous_real_toNNReal.prodMk continuous_const)
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun s : ℝ => f s.toNNReal y)
    (f' := fun s : ℝ => ft s.toNNReal y) (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast hab)
    hc.continuousOn (fun s hs => by
      have hs0 : (0 : ℝ) ≤ s := a.2.trans hs.1.le
      have h := hdt s.toNNReal y
      have e : (s.toNNReal).val = s := Real.coe_toNNReal _ hs0
      rw [e] at h
      exact h.mono (fun r hr => le_of_lt (lt_of_le_of_lt hs0 hr)))
    (hc'.intervalIntegrable _ _)
  rw [this]
  simp


/-- Uniform continuity of a continuous function of two times on `[0,T]²`. -/
lemma exists_uc2 {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Continuous g) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q : ℝ≥0 × ℝ≥0, p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T → q ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T →
      dist p q < δ → |g p - g q| < ε := by
  have huc := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).prod
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))).uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun p q hp hq hpq => ?_⟩
  have := h p hp q hq hpq
  rwa [Real.dist_eq] at this

lemma grid_real (t : ℝ≥0) (N k : ℕ) (hN : 0 < N) :
    (((k : ℝ≥0) * t / N : ℝ≥0) : ℝ) = (k : ℝ) * t / N := by push_cast; rfl

/-- Riemann sums for the time derivative along a continuous path. -/
lemma time_sums_tendsto {f ft : ℝ≥0 → (Fin d → ℝ) → ℝ}
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x) (ft t x) (Set.Ici 0) t.val)
    {x : ℝ≥0 → (Fin d → ℝ)} (hx : Continuous x) (t : ℝ≥0) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => ∑ k ∈ range (N n),
      (f (((k : ℝ≥0) + 1) * t / N n) (x (((k : ℝ≥0) + 1) * t / N n)) -
        f ((k : ℝ≥0) * t / N n) (x (((k : ℝ≥0) + 1) * t / N n))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, ft s.toNNReal (x s.toNNReal))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / ((t : ℝ) + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hG : Continuous (fun p : ℝ≥0 × ℝ≥0 => ft p.1 (x p.2)) :=
    hft.comp (continuous_fst.prodMk (hx.comp continuous_snd))
  obtain ⟨δ, hδ, hδc⟩ := exists_uc2 hG t hε'0
  obtain ⟨n1, hn1⟩ := exists_nat_gt ((t : ℝ) / δ)
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop (n1 + 1)))
  refine ⟨n0, fun n hn => ?_⟩
  have hNn : n1 + 1 ≤ N n := hn0 n hn
  have hNpos : 0 < N n := by omega
  have hNr : (0 : ℝ) < N n := by exact_mod_cast hNpos
  set tk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * t / N n with htk
  have htk_succ : ∀ k : ℕ, ((k : ℝ≥0) + 1) * t / N n = tk (k + 1) := by
    intro k; simp [htk]
  have hmono : Monotone tk := monotone_grid t (N n)
  have hint : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ => ft s.toNNReal (x s.toNNReal)) volume
      (tk k : ℝ) (tk (k + 1) : ℝ) := fun k =>
    (hft.comp ((continuous_real_toNNReal).prodMk (hx.comp continuous_real_toNNReal))).intervalIntegrable _ _
  have hI : ∫ s in (0 : ℝ)..t, ft s.toNNReal (x s.toNNReal) =
      ∑ k ∈ range (N n), ∫ s in (tk k : ℝ)..(tk (k + 1) : ℝ), ft s.toNNReal (x s.toNNReal) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint k)]
    have h0 : (tk 0 : ℝ) = 0 := by simp [htk]
    have hN' : (tk (N n) : ℝ) = t := by
      simp only [htk]
      have : (N n : ℝ≥0) ≠ 0 := by exact_mod_cast hNpos.ne'
      rw [mul_div_assoc, mul_div_cancel₀ _ this]
    rw [h0, hN']
  have hA : ∀ k ∈ range (N n),
      f (((k : ℝ≥0) + 1) * t / N n) (x (((k : ℝ≥0) + 1) * t / N n)) -
        f ((k : ℝ≥0) * t / N n) (x (((k : ℝ≥0) + 1) * t / N n)) =
      ∫ s in (tk k : ℝ)..(tk (k + 1) : ℝ), ft s.toNNReal (x (tk (k + 1))) := by
    intro k _
    rw [htk_succ]
    exact ftc_time hf hft hdt _ (hmono (Nat.le_succ k))
  rw [Real.dist_eq, Finset.sum_congr rfl hA, hI, ← Finset.sum_sub_distrib]
  have hmesh : ∀ k : ℕ, ((tk (k + 1) : ℝ) - tk k) = (t : ℝ) / N n := by
    intro k; simp only [htk]; push_cast; field_simp; ring
  have hbound : ∀ k ∈ range (N n),
      |(∫ s in (tk k : ℝ)..(tk (k + 1) : ℝ), ft s.toNNReal (x (tk (k + 1)))) -
        ∫ s in (tk k : ℝ)..(tk (k + 1) : ℝ), ft s.toNNReal (x s.toNNReal)| ≤
          ε' * ((t : ℝ) / N n) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hle : (tk k : ℝ) ≤ tk (k + 1) := by exact_mod_cast hmono (Nat.le_succ k)
    have hi1 : IntervalIntegrable (fun s : ℝ => ft s.toNNReal (x (tk (k + 1)))) volume
        (tk k : ℝ) (tk (k + 1) : ℝ) :=
      (hft.comp ((continuous_real_toNNReal).prodMk continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 (hint k)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (tk k : ℝ))
      (b := (tk (k + 1) : ℝ)) (C := ε')
      (f := fun s => ft s.toNNReal (x (tk (k + 1))) - ft s.toNNReal (x s.toNNReal)) (fun s hs => by
        rw [Set.uIoc_of_le hle] at hs
        have hs0 : (0 : ℝ) ≤ s := (tk k).2.trans hs.1.le
        have hst : s.toNNReal ≤ t := by
          rw [Real.toNNReal_le_iff_le_coe]
          exact hs.2.trans (by exact_mod_cast grid_le t (N n) (k + 1) hk')
        have hk1t : tk (k + 1) ≤ t := grid_le t (N n) (k + 1) hk'
        have hd : dist (s.toNNReal, tk (k + 1)) (s.toNNReal, s.toNNReal) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, NNReal.dist_eq, Real.coe_toNNReal _ hs0]
          rw [abs_of_nonneg (by linarith [hs.2])]
          have : (tk (k + 1) : ℝ) - s ≤ (t : ℝ) / N n := by rw [← hmesh k]; linarith [hs.1]
          refine this.trans_lt ?_
          have hnr : (t : ℝ) / δ < N n := hn1.trans (by exact_mod_cast (by omega : n1 < N n))
          rw [div_lt_iff₀ hNr]; rw [div_lt_iff₀ hδ] at hnr; linarith
        have := hδc (s.toNNReal, tk (k + 1)) (s.toNNReal, s.toNNReal)
          ⟨⟨bot_le, hst⟩, ⟨bot_le, hk1t⟩⟩ ⟨⟨bot_le, hst⟩, ⟨bot_le, hst⟩⟩ hd
        rw [Real.norm_eq_abs]; exact this.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hmesh k] at this
    exact this
  calc |∑ k ∈ range (N n), ((∫ s in (tk k : ℝ)..(tk (k + 1) : ℝ), ft s.toNNReal (x (tk (k + 1)))) -
        ∫ s in (tk k : ℝ)..(tk (k + 1) : ℝ), ft s.toNNReal (x s.toNNReal))|
      ≤ ∑ k ∈ range (N n), ε' * ((t : ℝ) / N n) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbound)
    _ = ε' * t := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := by
        rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [t.2]


lemma box_norm_le {y z q : Fin d → ℝ} {R : ℝ} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hq : ∀ i, q i ∈ Set.uIcc (y i) (z i)) : ‖q‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_
  have h1 : ‖y i‖ ≤ R := (norm_le_pi_norm y i).trans hy
  have h2 : ‖z i‖ ≤ R := (norm_le_pi_norm z i).trans hz
  rw [Real.norm_eq_abs] at *
  rcases Set.mem_uIcc.mp (hq i) with h | h
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, h.1], by linarith [(abs_le.mp h2).2, h.2]⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp h2).1, h.1], by linarith [(abs_le.mp h1).2, h.2]⟩

lemma box_dist_le {y z q : Fin d → ℝ} (hq : ∀ i, q i ∈ Set.uIcc (y i) (z i)) :
    dist q y ≤ dist z y := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rw [Real.dist_eq]
  have h1 : |q i - y i| ≤ |z i - y i| := Set.abs_sub_left_of_mem_uIcc (hq i)
  have h2 : |z i - y i| ≤ dist z y := by rw [← Real.dist_eq]; exact dist_le_pi_dist z y i
  exact h1.trans h2

/-- Uniform continuity of the Hessian on `[0, T] × closedBall 0 R`. -/
lemma fxx_uc {fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j)) (T R : ℝ)
    (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ≥0, (s : ℝ) ≤ T → ∀ y q : Fin d → ℝ, ‖y‖ ≤ R → ‖q‖ ≤ R → dist q y < δ →
      ∀ i j, |fxx s q i j - fxx s y i j| ≤ ε := by
  set Φ : ℝ≥0 × (Fin d → ℝ) → (Fin d → Fin d → ℝ) := fun z => fxx z.1 z.2 with hΦ
  have hΦc : Continuous Φ := continuous_pi fun i => continuous_pi fun j => hfxx i j
  have hK : IsCompact (Set.Icc (0 : ℝ≥0) T.toNNReal ×ˢ Metric.closedBall (0 : Fin d → ℝ) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc := hK.uniformContinuousOn_of_continuous hΦc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun s hs y q hy hq hqy i j => ?_⟩
  have hsT : s ≤ T.toNNReal := by rw [Real.le_toNNReal_iff_coe_le hT]; exact hs
  have hmem : ∀ p : Fin d → ℝ, ‖p‖ ≤ R → (s, p) ∈ Set.Icc (0 : ℝ≥0) T.toNNReal ×ˢ
      Metric.closedBall (0 : Fin d → ℝ) R := fun p hp => ⟨⟨bot_le, hsT⟩, by simpa using hp⟩
  have hd : dist (s, q) (s, y) < δ := by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hqy
  have := h (s, q) (hmem q hq) (s, y) (hmem y hy) hd
  have h1 : |fxx s q i j - fxx s y i j| ≤ dist (Φ (s, q)) (Φ (s, y)) := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (Φ (s, q) i) (Φ (s, y) i) j).trans (dist_le_pi_dist _ _ i)
  exact h1.trans this.le


/-- Mesh control: for `N` large, consecutive grid points are within `δ`. -/
lemma eventually_mesh_lt (t : ℝ≥0) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n in atTop, 0 < N n ∧ ∀ k : ℕ,
      dist (((k : ℝ≥0) + 1) * t / N n) ((k : ℝ≥0) * t / N n) < δ := by
  obtain ⟨n1, hn1⟩ := exists_nat_gt ((t : ℝ) / δ)
  filter_upwards [hN.eventually (eventually_ge_atTop (n1 + 1))] with n hn
  have hNpos : 0 < N n := by omega
  refine ⟨hNpos, fun k => ?_⟩
  have hNr : (0 : ℝ) < N n := by exact_mod_cast hNpos
  rw [NNReal.dist_eq]
  have e : ((((k : ℝ≥0) + 1) * t / N n : ℝ≥0) : ℝ) - (((k : ℝ≥0) * t / N n : ℝ≥0) : ℝ) =
      (t : ℝ) / N n := by push_cast; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  have hnr : (t : ℝ) / δ < N n := hn1.trans (by exact_mod_cast (by omega : n1 < N n))
  rw [div_lt_iff₀ hNr]; rw [div_lt_iff₀ hδ] at hnr; linarith

/-- Cross terms between a bounded-variation path and a continuous path vanish. -/
lemma cross_tendsto {v w : ℝ≥0 → ℝ} {t : ℝ≥0} (hvbv : BoundedVariationOn v (Set.Icc 0 t))
    (hw : Continuous w) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {c : ℕ → ℕ → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hc : ∀ n k, k < N n → |c n k| ≤ C) :
    Tendsto (fun n => ∑ k ∈ range (N n), c n k *
      (v (((k : ℝ≥0) + 1) * t / N n) - v ((k : ℝ≥0) * t / N n)) *
      (w (((k : ℝ≥0) + 1) * t / N n) - w ((k : ℝ≥0) * t / N n))) atTop (𝓝 0) := by
  set V := (eVariationOn v (Set.Icc 0 t)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / ((C + 1) * (V + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδc⟩ := exists_uc hw t hε'0
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (eventually_mesh_lt t hN hδ)
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨hNpos, hmesh⟩ := hn0 n hn
  rw [Real.dist_eq, sub_zero]
  have hb : ∀ k ∈ range (N n), |c n k * (v (((k : ℝ≥0) + 1) * t / N n) - v ((k : ℝ≥0) * t / N n)) *
      (w (((k : ℝ≥0) + 1) * t / N n) - w ((k : ℝ≥0) * t / N n))| ≤
        C * ε' * |v (((k : ℝ≥0) + 1) * t / N n) - v ((k : ℝ≥0) * t / N n)| := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hw' := hδc _ _ (by exact_mod_cast grid_le t (N n) (k + 1) hk')
      (grid_le t (N n) k hk'.le) (hmesh k)
    rw [abs_mul, abs_mul]
    have := mul_le_mul (hc n k hk') hw' (abs_nonneg _) hC0
    nlinarith [abs_nonneg (v (((k : ℝ≥0) + 1) * t / N n) - v ((k : ℝ≥0) * t / N n)),
      abs_nonneg (c n k)]
  calc |∑ k ∈ range (N n), c n k * (v (((k : ℝ≥0) + 1) * t / N n) - v ((k : ℝ≥0) * t / N n)) *
        (w (((k : ℝ≥0) + 1) * t / N n) - w ((k : ℝ≥0) * t / N n))|
      ≤ ∑ k ∈ range (N n), C * ε' * |v (((k : ℝ≥0) + 1) * t / N n) - v ((k : ℝ≥0) * t / N n)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)
    _ ≤ C * ε' * V := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_abs_incr_le hvbv t le_rfl (N n)) (by positivity)
    _ < ε := by
        rw [hε']
        have h1 : C * (ε / ((C + 1) * (V + 1))) * V = ε * (C / (C + 1)) * (V / (V + 1)) := by
          field_simp
        rw [h1]
        have h2 : C / (C + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have h3 : V / (V + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have h4 : 0 ≤ C / (C + 1) := by positivity
        have h5 : 0 ≤ V / (V + 1) := by positivity
        have h6 : (C / (C + 1)) * (V / (V + 1)) < 1 := by
          calc (C / (C + 1)) * (V / (V + 1)) ≤ 1 * (V / (V + 1)) :=
                mul_le_mul_of_nonneg_right h2.le h5
            _ < 1 := by rw [one_mul]; exact h3
        calc ε * (C / (C + 1)) * (V / (V + 1)) = ε * ((C / (C + 1)) * (V / (V + 1))) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left h6 hε
          _ = ε := mul_one ε


lemma sum_sq_le_sq_sum_abs (s : Finset ℕ) (a : ℕ → ℝ) : ∑ k ∈ s, a k ^ 2 ≤ (∑ k ∈ s, |a k|) ^ 2 := by
  have hS : 0 ≤ ∑ k ∈ s, |a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ k ∈ s, a k ^ 2 ≤ ∑ k ∈ s, |a k| * ∑ j ∈ s, |a j| := Finset.sum_le_sum fun k hk => by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |a j|)
          (fun j _ => abs_nonneg _) hk) (abs_nonneg _)
    _ = (∑ k ∈ s, |a k|) ^ 2 := by rw [← Finset.sum_mul]; ring

/-- The second-order Taylor remainders along a partition vanish in the limit. -/
lemma remainder_tendsto {f : ℝ≥0 → (Fin d → ℝ) → ℝ} {fx : ℝ≥0 → (Fin d → ℝ) → Fin d → ℝ}
    {fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j))
    (hdx : ∀ t x i, HasDerivAt (fun r => f t (Function.update x i r)) (fx t x i) (x i))
    (hdxx : ∀ t x i j, HasDerivAt (fun r => fx t (Function.update x j r) i) (fxx t x i j) (x j))
    {x v m : ℝ≥0 → Fin d → ℝ} (hxvm : ∀ s i, x s i = x 0 i + v s i + m s i)
    (hvc : ∀ i, Continuous (fun s => v s i)) (hmc : ∀ i, Continuous (fun s => m s i)) (t : ℝ≥0)
    (hvbv : ∀ i, BoundedVariationOn (fun s => v s i) (Set.Icc 0 t))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hQ : ∀ i, ∃ B, ∀ n, ∑ k ∈ range (N n),
      (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) ^ 2 ≤ B) :
    Tendsto (fun n => ∑ k ∈ range (N n),
      (f ((k : ℝ≥0) * t / N n) (x (((k : ℝ≥0) + 1) * t / N n)) -
        f ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) -
        ∑ i, fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
          (x (((k : ℝ≥0) + 1) * t / N n) i - x ((k : ℝ≥0) * t / N n) i) -
        (1 / 2) * ∑ i, ∑ j, fxx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i j *
          (x (((k : ℝ≥0) + 1) * t / N n) i - x ((k : ℝ≥0) * t / N n) i) *
          (x (((k : ℝ≥0) + 1) * t / N n) j - x ((k : ℝ≥0) * t / N n) j))) atTop (𝓝 0) := by
  classical
  choose B hB using hQ
  have hxc : Continuous x := by
    refine continuous_pi fun i => ?_
    have e : (fun s => x s i) = fun s => x 0 i + v s i + m s i := funext fun s => hxvm s i
    rw [e]; exact (continuous_const.add (hvc i)).add (hmc i)
  set Var : Fin d → ℝ := fun i => (eVariationOn (fun s => v s i) (Set.Icc 0 t)).toReal with hVar
  set W : ℝ := ∑ i, (2 * Var i ^ 2 + 2 * B i) with hW
  have hB0 : ∀ i, 0 ≤ B i := fun i => (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hB i 0)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => by have := hB0 i; positivity
  -- bound on the path
  obtain ⟨u, -, humax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
    (Set.nonempty_Icc.mpr bot_le) (continuous_norm.comp hxc).continuousOn
  set R := ‖x u‖ with hR
  have hxR : ∀ s ≤ t, ‖x s‖ ≤ R := fun s hs => by have := humax ⟨bot_le, hs⟩; simpa using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (6 * (d + 1) * (W + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ1, hδ1, hfxxuc⟩ := fxx_uc hfxx t R t.2 hε'0
  have hxuc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
    hxc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hxuc
  obtain ⟨δ2, hδ2, hxδ⟩ := hxuc δ1 hδ1
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (eventually_mesh_lt t hN hδ2)
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨hNpos, hmesh⟩ := hn0 n hn
  rw [Real.dist_eq, sub_zero]
  set tk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * t / N n with htk
  set tk1 : ℕ → ℝ≥0 := fun k => ((k : ℝ≥0) + 1) * t / N n with htk1
  set h : ℕ → Fin d → ℝ := fun k i => x (tk1 k) i - x (tk k) i with hh
  -- Taylor bound for each cell
  have hcell : ∀ k ∈ range (N n), |f (tk k) (x (tk1 k)) - f (tk k) (x (tk k)) -
      ∑ i, fx (tk k) (x (tk k)) i * (x (tk1 k) i - x (tk k) i) -
      (1 / 2) * ∑ i, ∑ j, fxx (tk k) (x (tk k)) i j * (x (tk1 k) i - x (tk k) i) *
        (x (tk1 k) j - x (tk k) j)| ≤ 6 * ε' * (∑ i, |h k i|) ^ 2 := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hkt : tk k ≤ t := grid_le t (N n) k hk'.le
    have hk1t : tk1 k ≤ t := by simp only [htk1]; exact_mod_cast grid_le t (N n) (k + 1) hk'
    have hsymm : ∀ y i j, fxx (tk k) y i j = fxx (tk k) y j i :=
      fun y i j => fxx_symm (hdx (tk k)) (hdxx (tk k))
        (fun i j => (hfxx i j).comp (continuous_const.prodMk continuous_id)) y i j
    have hdist : dist (x (tk1 k)) (x (tk k)) < δ1 :=
      hxδ _ ⟨bot_le, hk1t⟩ _ ⟨bot_le, hkt⟩ (hmesh k)
    exact taylor_box (hdx (tk k)) (hdxx (tk k)) hsymm (x (tk k)) (x (tk1 k)) hε'0.le
      (fun q hq i j => hfxxuc (tk k) (by exact_mod_cast hkt) (x (tk k)) q (hxR _ hkt)
        (box_norm_le (hxR _ hkt) (hxR _ hk1t) hq)
        ((box_dist_le hq).trans_lt hdist) i j)
  -- sum of squared increments
  have hhsq : ∀ i, ∑ k ∈ range (N n), h k i ^ 2 ≤ 2 * Var i ^ 2 + 2 * B i := by
    intro i
    have hdec : ∀ k, h k i = (v (tk1 k) i - v (tk k) i) + (m (tk1 k) i - m (tk k) i) := by
      intro k
      show x (tk1 k) i - x (tk k) i = _
      rw [hxvm (tk1 k) i, hxvm (tk k) i]; ring
    calc ∑ k ∈ range (N n), h k i ^ 2
        ≤ ∑ k ∈ range (N n), (2 * (v (tk1 k) i - v (tk k) i) ^ 2 +
            2 * (m (tk1 k) i - m (tk k) i) ^ 2) := Finset.sum_le_sum fun k _ => by
          rw [hdec]; nlinarith [sq_nonneg ((v (tk1 k) i - v (tk k) i) - (m (tk1 k) i - m (tk k) i))]
      _ = 2 * ∑ k ∈ range (N n), (v (tk1 k) i - v (tk k) i) ^ 2 +
            2 * ∑ k ∈ range (N n), (m (tk1 k) i - m (tk k) i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * Var i ^ 2 + 2 * B i := by
          gcongr
          · refine (sum_sq_le_sq_sum_abs _ _).trans ?_
            have := sum_abs_incr_le (hvbv i) t le_rfl (N n)
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) this 2
          · exact hB i n
  have hHsq : ∀ k, (∑ i, |h k i|) ^ 2 ≤ (d : ℝ) * ∑ i, h k i ^ 2 := by
    intro k
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i => |h k i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at this
    exact this
  calc |∑ k ∈ range (N n), _| ≤ ∑ k ∈ range (N n), 6 * ε' * (∑ i, |h k i|) ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
    _ ≤ ∑ k ∈ range (N n), 6 * ε' * ((d : ℝ) * ∑ i, h k i ^ 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hHsq k) (by positivity)
    _ = 6 * ε' * d * ∑ i, ∑ k ∈ range (N n), h k i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; ring
    _ ≤ 6 * ε' * d * W := by
        gcongr
        exact Finset.sum_le_sum fun i _ => hhsq i
    _ < ε := by
        rw [hε']
        have : 6 * (ε / (6 * (d + 1) * (W + 1))) * d * W = ε * ((d / (d + 1)) * (W / (W + 1))) := by
          field_simp
        rw [this]
        have h2 : (d : ℝ) / (d + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have h3 : W / (W + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have h6 : ((d : ℝ) / (d + 1)) * (W / (W + 1)) < 1 := by
          calc ((d : ℝ) / (d + 1)) * (W / (W + 1)) ≤ 1 * (W / (W + 1)) :=
                mul_le_mul_of_nonneg_right h2.le (by positivity)
            _ < 1 := by rw [one_mul]; exact h3
        calc ε * ((d / (d + 1)) * (W / (W + 1))) < ε * 1 := mul_lt_mul_of_pos_left h6 hε
          _ = ε := mul_one ε


/-- **Pathwise Itô formula** along a sequence of uniform partitions: if the first-order
martingale sums, the Hessian-weighted cross products and the quadratic variations of the
martingale part converge (resp. stay bounded), the change of variables identity holds for the
path. -/
theorem pathwise_ito {f ft : ℝ≥0 → (Fin d → ℝ) → ℝ} {fx : ℝ≥0 → (Fin d → ℝ) → Fin d → ℝ}
    {fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hfx : ∀ i, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fx z.1 z.2 i))
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x) (ft t x) (Set.Ici 0) t.val)
    (hdx : ∀ t x i, HasDerivAt (fun r => f t (Function.update x i r)) (fx t x i) (x i))
    (hdxx : ∀ t x i j, HasDerivAt (fun r => fx t (Function.update x j r) i) (fxx t x i j) (x j))
    {x v m : ℝ≥0 → Fin d → ℝ} (hxvm : ∀ s i, x s i = x 0 i + v s i + m s i)
    (hvc : ∀ i, Continuous (fun s => v s i)) (hmc : ∀ i, Continuous (fun s => m s i)) (t : ℝ≥0)
    (hvbv : ∀ i, BoundedVariationOn (fun s => v s i) (Set.Icc 0 t))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {K J : Fin d → ℝ} {L : Fin d → Fin d → ℝ}
    (hK : ∀ i, Tendsto (fun n => ∑ k ∈ range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (v (((k : ℝ≥0) + 1) * t / N n) i - v ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (K i)))
    (hJ : ∀ i, Tendsto (fun n => ∑ k ∈ range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (J i)))
    (hL : ∀ i j, Tendsto (fun n => ∑ k ∈ range (N n),
      fxx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i j *
        ((m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) *
          (m (((k : ℝ≥0) + 1) * t / N n) j - m ((k : ℝ≥0) * t / N n) j))) atTop (𝓝 (L i j)))
    (hQ : ∀ i, ∃ B, ∀ n, ∑ k ∈ range (N n),
      (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) ^ 2 ≤ B) :
    f t (x t) - f 0 (x 0) = (∫ s in (0 : ℝ)..t, ft s.toNNReal (x s.toNNReal)) +
      ∑ i, K i + ∑ i, J i + (1 / 2) * ∑ i, ∑ j, L i j := by
  have hxc : Continuous x := by
    refine continuous_pi fun i => ?_
    have e : (fun s => x s i) = fun s => x 0 i + v s i + m s i := funext fun s => hxvm s i
    rw [e]; exact (continuous_const.add (hvc i)).add (hmc i)
  -- notation
  set tk : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) * t / N n with htk
  set tk1 : ℕ → ℕ → ℝ≥0 := fun n k => ((k : ℝ≥0) + 1) * t / N n with htk1
  set A : ℕ → ℝ := fun n => ∑ k ∈ range (N n),
    (f (tk1 n k) (x (tk1 n k)) - f (tk n k) (x (tk1 n k))) with hA
  set Bn : ℕ → ℝ := fun n => ∑ k ∈ range (N n),
    (f (tk n k) (x (tk1 n k)) - f (tk n k) (x (tk n k))) with hBn
  set M1 : ℕ → ℝ := fun n => ∑ k ∈ range (N n), ∑ i, fx (tk n k) (x (tk n k)) i *
    (x (tk1 n k) i - x (tk n k) i) with hM1
  set M2 : ℕ → ℝ := fun n => ∑ k ∈ range (N n), (1 / 2) * ∑ i, ∑ j,
    fxx (tk n k) (x (tk n k)) i j * (x (tk1 n k) i - x (tk n k) i) *
      (x (tk1 n k) j - x (tk n k) j) with hM2
  -- time part
  have hAlim : Tendsto A atTop (𝓝 (∫ s in (0 : ℝ)..t, ft s.toNNReal (x s.toNNReal))) :=
    time_sums_tendsto hf hft hdt hxc t hN
  -- remainder
  have hRlim : Tendsto (fun n => Bn n - M1 n - M2 n) atTop (𝓝 0) := by
    have := remainder_tendsto hfxx hdx hdxx hxvm hvc hmc t hvbv hN hQ
    refine this.congr fun n => ?_
    simp only [hBn, hM1, hM2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  -- first order
  have hM1lim : Tendsto M1 atTop (𝓝 (∑ i, K i + ∑ i, J i)) := by
    have hdec : ∀ n, M1 n = ∑ i, (∑ k ∈ range (N n), fx (tk n k) (x (tk n k)) i *
        (v (tk1 n k) i - v (tk n k) i)) + ∑ i, (∑ k ∈ range (N n), fx (tk n k) (x (tk n k)) i *
        (m (tk1 n k) i - m (tk n k) i)) := by
      intro n
      simp only [hM1]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hxvm (tk1 n k) i, hxvm (tk n k) i]; ring
    refine Tendsto.congr (fun n => (hdec n).symm) ?_
    exact (tendsto_finset_sum _ fun i _ => hK i).add (tendsto_finset_sum _ fun i _ => hJ i)
  -- second order
  have hM2lim : Tendsto M2 atTop (𝓝 ((1 / 2) * ∑ i, ∑ j, L i j)) := by
    -- boundedness of the Hessian along the path
    have hbnd : ∀ i j, ∃ C, 0 ≤ C ∧ ∀ s ≤ t, |fxx s (x s) i j| ≤ C := by
      intro i j
      have hc : Continuous (fun s => |fxx s (x s) i j|) :=
        ((hfxx i j).comp (continuous_id.prodMk hxc)).abs
      obtain ⟨u, -, hu⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
        (Set.nonempty_Icc.mpr bot_le) hc.continuousOn
      exact ⟨|fxx u (x u) i j|, abs_nonneg _, fun s hs => by
        have := hu ⟨bot_le, hs⟩; simpa using this⟩
    choose C hC0 hC using hbnd
    have hcoef : ∀ i j n k, k < N n → |fxx (tk n k) (x (tk n k)) i j| ≤ C i j :=
      fun i j n k hk => hC i j _ (grid_le t (N n) k hk.le)
    have hcr : ∀ (i j : Fin d) (w : ℝ≥0 → ℝ), Continuous w → Tendsto (fun n =>
        ∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j * (v (tk1 n k) i - v (tk n k) i) *
          (w (tk1 n k) - w (tk n k))) atTop (𝓝 0) := fun i j w hw =>
      cross_tendsto (hvbv i) hw hN (hC0 i j) (hcoef i j)
    have hcr' : ∀ (i j : Fin d) (w : ℝ≥0 → ℝ), Continuous w → Tendsto (fun n =>
        ∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j * (v (tk1 n k) j - v (tk n k) j) *
          (w (tk1 n k) - w (tk n k))) atTop (𝓝 0) := fun i j w hw =>
      cross_tendsto (hvbv j) hw hN (hC0 i j) (hcoef i j)
    have hdec : ∀ n, M2 n = (1 / 2) * ∑ i, ∑ j, ((∑ k ∈ range (N n),
        fxx (tk n k) (x (tk n k)) i j * ((m (tk1 n k) i - m (tk n k) i) *
          (m (tk1 n k) j - m (tk n k) j))) +
        (∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j * (v (tk1 n k) i - v (tk n k) i) *
          (fun s => v s j) (tk1 n k) - ∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j *
          (v (tk1 n k) i - v (tk n k) i) * (fun s => v s j) (tk n k)) +
        (∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j * (v (tk1 n k) i - v (tk n k) i) *
          ((fun s => m s j) (tk1 n k) - (fun s => m s j) (tk n k))) +
        (∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j * (v (tk1 n k) j - v (tk n k) j) *
          ((fun s => m s i) (tk1 n k) - (fun s => m s i) (tk n k)))) := by
      intro n
      simp only [hM2, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hxvm (tk1 n k) i, hxvm (tk n k) i, hxvm (tk1 n k) j, hxvm (tk n k) j]; ring
    refine Tendsto.congr (fun n => (hdec n).symm) ?_
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_)
    have h1 := hL i j
    have h2 : Tendsto (fun n => ∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j *
        (v (tk1 n k) i - v (tk n k) i) * (fun s => v s j) (tk1 n k) -
        ∑ k ∈ range (N n), fxx (tk n k) (x (tk n k)) i j * (v (tk1 n k) i - v (tk n k) i) *
          (fun s => v s j) (tk n k)) atTop (𝓝 0) := by
      refine (hcr i j (fun s => v s j) (hvc j)).congr fun n => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := hcr i j (fun s => m s j) (hmc j)
    have h4 := hcr' i j (fun s => m s i) (hmc i)
    simpa using ((h1.add h2).add h3).add h4
  -- combine
  have hBlim : Tendsto Bn atTop (𝓝 (∑ i, K i + ∑ i, J i + (1 / 2) * ∑ i, ∑ j, L i j)) := by
    have := (hM1lim.add hM2lim).add hRlim
    simp only [add_zero] at this
    refine this.congr fun n => ?_
    ring
  have htel : ∀ᶠ n in atTop, f t (x t) - f 0 (x 0) = A n + Bn n := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    simp only [hA, hBn, ← Finset.sum_add_distrib]
    have e : ∀ k ∈ range (N n), f (tk1 n k) (x (tk1 n k)) - f (tk n k) (x (tk1 n k)) +
        (f (tk n k) (x (tk1 n k)) - f (tk n k) (x (tk n k))) =
        f (tk n (k + 1)) (x (tk n (k + 1))) - f (tk n k) (x (tk n k)) := by
      intro k _
      have : tk1 n k = tk n (k + 1) := by simp [htk, htk1]
      rw [this]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun k => f (tk n k) (x (tk n k)))]
    have h0 : tk n 0 = 0 := by simp [htk]
    have hNt : tk n (N n) = t := by
      simp only [htk]
      have : (N n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
      rw [mul_div_assoc, mul_div_cancel₀ _ this]
    rw [h0, hNt]
  have hlim := hAlim.add hBlim
  have hconst : Tendsto (fun n => A n + Bn n) atTop (𝓝 (f t (x t) - f 0 (x 0))) :=
    tendsto_const_nhds.congr' (htel.mono fun n hn => hn)
  rw [tendsto_nhds_unique hconst hlim]
  ring

end EthierKurtz.ItoAux


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem solution {d : ℕ} (f ft : ℝ≥0 → (Fin d → ℝ) → ℝ)
    (fx : ℝ≥0 → (Fin d → ℝ) → Fin d → ℝ) (fxx : ℝ≥0 → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (hf : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => f z.1 z.2))
    (hft : Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => ft z.1 z.2))
    (hfx : ∀ i, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fx z.1 z.2 i))
    (hfxx : ∀ i j, Continuous (fun z : ℝ≥0 × (Fin d → ℝ) => fxx z.1 z.2 i j))
    (hdt : ∀ t x, HasDerivWithinAt (fun s : ℝ => f s.toNNReal x) (ft t x) (Set.Ici 0) t.val)
    (hdx : ∀ t x i, HasDerivAt (fun r => f t (Function.update x i r)) (fx t x i) (x i))
    (hdxx : ∀ t x i j, HasDerivAt (fun r => fx t (Function.update x j r) i) (fxx t x i j) (x j))
    (x v m : ℝ≥0 → Fin d → ℝ) (hxvm : ∀ s i, x s i = x 0 i + v s i + m s i)
    (hvc : ∀ i, Continuous (fun s => v s i)) (hmc : ∀ i, Continuous (fun s => m s i))
    (t : ℝ≥0) (hvbv : ∀ i, BoundedVariationOn (fun s => v s i) (Set.Icc 0 t))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (K J : Fin d → ℝ) (L : Fin d → Fin d → ℝ)
    (hK : ∀ i, Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (v (((k : ℝ≥0) + 1) * t / N n) i - v ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (K i)))
    (hJ : ∀ i, Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      fx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i *
        (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i)) atTop (𝓝 (J i)))
    (hL : ∀ i j, Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      fxx ((k : ℝ≥0) * t / N n) (x ((k : ℝ≥0) * t / N n)) i j *
        ((m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) *
          (m (((k : ℝ≥0) + 1) * t / N n) j - m ((k : ℝ≥0) * t / N n) j))) atTop (𝓝 (L i j)))
    (hQ : ∀ i, ∃ B : ℝ, ∀ n, ∑ k ∈ Finset.range (N n),
      (m (((k : ℝ≥0) + 1) * t / N n) i - m ((k : ℝ≥0) * t / N n) i) ^ 2 ≤ B) :
    f t (x t) - f 0 (x 0) = (∫ s in (0 : ℝ)..t, ft s.toNNReal (x s.toNNReal)) +
      ∑ i, K i + ∑ i, J i + (1 / 2 : ℝ) * ∑ i, ∑ j, L i j :=
  EthierKurtz.ItoAux.pathwise_ito hf hft hfx hfxx hdt hdx hdxx hxvm hvc hmc t hvbv hN hK hJ hL hQ
