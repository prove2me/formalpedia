-- Prove2me | solution 1 for EthierKurtz.ItoV.weighted_quadratic_variation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:45:41.773837+00:00
-- url     : https://prove2.me/submissions/d1273a56-9db3-48a0-b24e-f636407740ea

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

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

lemma tim_add {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω + g i ω) l (fun ω => F ω + G ω) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have h1 := hf (ε / 2) (by positivity)
  have h2 := hg (ε / 2) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    (fun i => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := abs_add_le (f i ω - F ω) (g i ω - G ω)
  have e : f i ω + g i ω - (F ω + G ω) = (f i ω - F ω) + (g i ω - G ω) := by ring
  rw [e] at hω
  linarith [hcon.1, hcon.2]

lemma tim_const_mul {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (c : ℝ) :
    TendstoInMeasure P (fun i ω => c * f i ω) l (fun ω => c * F ω) := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc; simp only [zero_mul]
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    simp [not_le.mpr hε]; exact tendsto_const_nhds
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have hc' : 0 < |c| := abs_pos.mpr hc
  refine (hf (ε / |c|) (by positivity)).congr fun i => ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  rw [← mul_sub, abs_mul, div_le_iff₀ hc', mul_comm]

lemma tim_sub {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => F ω - G ω) := by
  have := tim_add hf (tim_const_mul hg (-1))
  simpa [sub_eq_add_neg] using this

lemma tim_const {ι : Type*} {l : Filter ι} (F : Ω → ℝ) :
    TendstoInMeasure P (fun _ : ι => F) l F := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; simp [not_le.mpr hε]; exact tendsto_const_nhds

lemma tim_congr_eventually {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (h : ∀ᶠ i in l, ∀ ω, f i ω = g i ω) :
    TendstoInMeasure P g l F := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with i hi
  simp only [hi]

/-- A limit in measure of a.e. nonnegative functions is a.e. nonnegative. -/
lemma tim_nonneg [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (hpos : ∀ n ω, 0 ≤ f n ω) : ∀ᵐ ω ∂P, 0 ≤ F ω := by
  obtain ⟨ns, -, hns⟩ := hf.exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  exact ge_of_tendsto' hω fun n => hpos _ ω

/-- Products with a fixed function preserve convergence in measure (finite measure). -/
lemma tim_mul_left [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (G : Ω → ℝ)
    (hfm : ∀ n, AEStronglyMeasurable (f n) P) (hGm : AEStronglyMeasurable G P)
    (hf : TendstoInMeasure P f atTop F) :
    TendstoInMeasure P (fun n ω => G ω * f n ω) atTop (fun ω => G ω * F ω) := by
  have hm : ∀ n, AEStronglyMeasurable (fun ω => G ω * f n ω) P := fun n => hGm.mul (hfm n)
  rw [exists_seq_tendstoInMeasure_atTop_iff hm]
  intro ns hns
  obtain ⟨ns', hns', h⟩ := (hf.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [h] with ω hω
  exact tendsto_const_nhds.mul hω

end EthierKurtz.ItoAux


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Uniform-partition quadratic variation sum. -/
noncomputable def qvSum (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2

lemma qvSum_nonneg (N : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : 0 ≤ qvSum N s n ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qvSum_zero (N : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : qvSum N 0 n ω = 0 := by
  unfold qvSum; simp

/-- Monotonicity of QV sums along commensurable uniform partitions. -/
lemma qvSum_mono_commensurable (N : ℝ≥0 → Ω → ℝ) (a b c m : ℕ) (hab : a ≤ b) (ha : 0 < a)
    (ω : Ω) : qvSum N ((a : ℝ≥0) / (c + 1)) (a * (m + 1)) ω ≤
      qvSum N ((b : ℝ≥0) / (c + 1)) (b * (m + 1)) ω := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpt : ∀ (x : ℕ) (hx : 0 < x) (k : ℝ≥0), k * ((x : ℝ≥0) / (c + 1)) / ((x * (m + 1) : ℕ) : ℝ≥0)
      = k / ((c + 1) * (m + 1)) := by
    intro x hx k
    have hx' : (x : ℝ≥0) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast
    field_simp
  unfold qvSum
  simp only [hpt a ha, hpt b hb]
  have hsub : range (a * (m + 1)) ⊆ range (b * (m + 1)) :=
    Finset.range_subset_range.mpr (Nat.mul_le_mul_right _ hab)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _


/-- A continuous function monotone on the points `a/(c+1)` is monotone. -/
lemma monotone_of_rat {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (h : ∀ a b c : ℕ, a ≤ b → f ((a : ℝ≥0) / (c + 1)) ≤ f ((b : ℝ≥0) / (c + 1))) :
    Monotone f := by
  intro s t hst
  set d : ℕ → ℝ≥0 := fun j => ((⌊s * (j + 1)⌋₊ : ℕ) : ℝ≥0) / (j + 1)
  set e : ℕ → ℝ≥0 := fun j => ((⌈t * (j + 1)⌉₊ : ℕ) : ℝ≥0) / (j + 1)
  have hde : ∀ j, f (d j) ≤ f (e j) := by
    intro j
    apply h
    have h1 : (⌊s * (j + 1)⌋₊ : ℝ≥0) ≤ s * (j + 1) := Nat.floor_le (by positivity)
    have h2 : t * (j + 1) ≤ (⌈t * (j + 1)⌉₊ : ℝ≥0) := Nat.le_ceil _
    have : (⌊s * (j + 1)⌋₊ : ℝ≥0) ≤ (⌈t * (j + 1)⌉₊ : ℝ≥0) :=
      h1.trans ((mul_le_mul_of_nonneg_right hst (by positivity)).trans h2)
    exact_mod_cast this
  have hd : Tendsto d atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j : ℕ => (s : ℝ) - 1 / ((j : ℝ) + 1))
      (h := fun _ => (s : ℝ)) ?_ tendsto_const_nhds (fun j => ?_) (fun j => ?_)
    · simpa using (tendsto_const_nhds (x := (s : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.lt_floor_add_one (s * (j + 1))
      have h' : (s : ℝ) * ((j : ℝ) + 1) < ((⌊s * (j + 1)⌋₊ : ℝ≥0) : ℝ) + 1 := by exact_mod_cast this
      simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hj]
      push_cast at h' ⊢
      nlinarith
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.floor_le (a := s * (j + 1)) (by positivity)
      have h' : ((⌊s * (j + 1)⌋₊ : ℝ≥0) : ℝ) ≤ (s : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast this
      simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hj]
      push_cast at h' ⊢
      linarith
  have he : Tendsto e atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (t : ℝ))
      (h := fun j : ℕ => (t : ℝ) + 1 / ((j : ℝ) + 1)) tendsto_const_nhds ?_ (fun j => ?_) (fun j => ?_)
    · simpa using (tendsto_const_nhds (x := (t : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.le_ceil (t * (j + 1))
      have h' : (t : ℝ) * ((j : ℝ) + 1) ≤ ((⌈t * (j + 1)⌉₊ : ℝ≥0) : ℝ) := by exact_mod_cast this
      simp only [e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [le_div_iff₀ hj]
      push_cast at h' ⊢
      linarith
    · have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.ceil_lt_add_one (a := t * (j + 1)) (by positivity)
      have h' : ((⌈t * (j + 1)⌉₊ : ℝ≥0) : ℝ) < (t : ℝ) * ((j : ℝ) + 1) + 1 := by exact_mod_cast this
      simp only [e, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [div_le_iff₀ hj, add_mul, one_div, inv_mul_cancel₀ hj.ne']
      push_cast at h' ⊢
      linarith
  exact le_of_tendsto_of_tendsto ((hf.tendsto s).comp hd) ((hf.tendsto t).comp he)
    (Eventually.of_forall hde)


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


open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace EthierKurtz.ItoAux

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Weighted quadratic-variation sum. -/
noncomputable def wSum (G N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, G ((k : ℝ≥0) * t / n) ω *
    (N (((k : ℝ≥0) + 1) * t / n) ω - N ((k : ℝ≥0) * t / n) ω) ^ 2

lemma tim_finset_sum {P : Measure Ω} {ι : Type*} {l : Filter ι} (s : Finset ℕ)
    {f : ℕ → ι → Ω → ℝ} {F : ℕ → Ω → ℝ} (h : ∀ j ∈ s, TendstoInMeasure P (f j) l (F j)) :
    TendstoInMeasure P (fun i ω => ∑ j ∈ s, f j i ω) l (fun ω => ∑ j ∈ s, F j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tim_const (P := P) (l := l) (fun _ => (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tim_add (h a (mem_insert_self a s)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma eventually_small {P : Measure Ω} {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (h : TendstoInMeasure P f atTop F) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, P {ω | ε ≤ |f n ω - F ω|} ≤ δ := by
  rw [tendstoInMeasure_iff_dist] at h
  have := (ENNReal.tendsto_nhds_zero.mp (h ε hε)) δ hδ
  filter_upwards [this] with n hn
  simpa [Real.dist_eq] using hn

/-- Block decomposition of a weighted sum along a dyadic refinement. -/
lemma wSum_block (G N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m L : ℕ) (hL : 0 < L) (ω : Ω) :
    ∑ k ∈ range (2 ^ m * L), G (((k / L : ℕ) : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω *
        (N (((k : ℝ≥0) + 1) * t / ((2 ^ m * L : ℕ) : ℝ≥0)) ω -
          N ((k : ℝ≥0) * t / ((2 ^ m * L : ℕ) : ℝ≥0)) ω) ^ 2 =
      ∑ j ∈ range (2 ^ m), G ((j : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω *
        (qvSum N (((j : ℝ≥0) + 1) * t / ((2 ^ m : ℕ) : ℝ≥0)) ((j + 1) * L) ω -
          qvSum N ((j : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) (j * L) ω) := by
  set B : ℕ → ℝ := fun i => ∑ k ∈ range i,
    (N (((k : ℝ≥0) + 1) * t / ((2 ^ m * L : ℕ) : ℝ≥0)) ω -
      N ((k : ℝ≥0) * t / ((2 ^ m * L : ℕ) : ℝ≥0)) ω) ^ 2 with hB
  have hqv : ∀ j : ℕ, qvSum N ((j : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) (j * L) ω = B (j * L) := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp [hB, qvSum]
    unfold qvSum
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ a : ℝ≥0, a * ((j : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) / ((j * L : ℕ) : ℝ≥0) =
        a * t / ((2 ^ m * L : ℕ) : ℝ≥0) := by
      intro a
      have hj' : (j : ℝ≥0) ≠ 0 := by exact_mod_cast hj.ne'
      have hL' : (L : ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast; field_simp
    rw [e, e]
  have hqv' : ∀ j : ℕ, qvSum N (((j : ℝ≥0) + 1) * t / ((2 ^ m : ℕ) : ℝ≥0)) ((j + 1) * L) ω =
      B ((j + 1) * L) := by
    intro j; have := hqv (j + 1); push_cast at this ⊢; exact this
  simp_rw [hqv, hqv']
  have := sum_refine (fun j => G ((j : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω) B (2 ^ m) L hL
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hB, Finset.sum_range_succ_sub_sum]


/-- Measurable dyadic oscillation modulus of an integrand at scale `2^{-m}`. -/
noncomputable def dyMod (G : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  ⨆ p : ℕ × ℕ, (if m ≤ p.1 ∧ p.2 < 2 ^ p.1 then
    |G ((p.2 : ℝ≥0) * t / ((2 ^ p.1 : ℕ) : ℝ≥0)) ω -
      G (((p.2 / 2 ^ (p.1 - m) : ℕ) : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω| else 0)

lemma dyMod_facts {G : ℝ≥0 → Ω → ℝ} (hGc : ∀ ω, Continuous (fun s => G s ω))
    (t : ℝ≥0) (m : ℕ) (ω : Ω) :
    (∀ n k : ℕ, m ≤ n → k < 2 ^ n →
      |G ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω -
        G (((k / 2 ^ (n - m) : ℕ) : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω| ≤ dyMod G t m ω) ∧
      0 ≤ dyMod G t m ω := by
  classical
  obtain ⟨u, hu, humax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
    (Set.nonempty_Icc.mpr bot_le) ((hGc ω).abs).continuousOn
  set B := |G u ω|
  have hB : ∀ s ≤ t, |G s ω| ≤ B := fun s hs => by
    have := humax ⟨bot_le, hs⟩; simpa using this
  have hbdd : BddAbove (Set.range fun p : ℕ × ℕ => (if m ≤ p.1 ∧ p.2 < 2 ^ p.1 then
      |G ((p.2 : ℝ≥0) * t / ((2 ^ p.1 : ℕ) : ℝ≥0)) ω -
        G (((p.2 / 2 ^ (p.1 - m) : ℕ) : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω| else 0)) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨⟨n, k⟩, rfl⟩
    simp only
    split_ifs with h
    · refine (abs_sub _ _).trans ?_
      have h1 := hB _ (grid_le t _ k h.2.le)
      have hk : k / 2 ^ (n - m) ≤ 2 ^ m := by
        apply Nat.div_le_of_le_mul
        rw [← pow_add, Nat.sub_add_cancel h.1]; exact h.2.le
      have h2 := hB _ (grid_le t _ _ hk)
      linarith
    · have : 0 ≤ B := abs_nonneg _
      linarith
  refine ⟨fun n k hn hk => ?_, ?_⟩
  · refine le_trans ?_ (le_ciSup hbdd (n, k))
    simp [hn, hk]
  · refine le_trans ?_ (le_ciSup hbdd (0, 0))
    simp only
    split_ifs with h
    · exact abs_nonneg _
    · exact le_rfl

lemma dyMod_measurable {G : ℝ≥0 → Ω → ℝ} (hGm : ∀ s, Measurable (G s)) (t : ℝ≥0) (m : ℕ) :
    Measurable (dyMod G t m) := by
  unfold dyMod
  refine Measurable.iSup fun p => ?_
  split_ifs
  · exact ((hGm _).sub (hGm _)).abs
  · exact measurable_const

lemma dyMod_tendsto {G : ℝ≥0 → Ω → ℝ} (hGc : ∀ ω, Continuous (fun s => G s ω))
    (t : ℝ≥0) (ω : Ω) : Tendsto (fun m => dyMod G t m ω) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := exists_uc (hGc ω) t (by positivity : 0 < ε / 2)
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / ((t : ℝ) + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m0, fun m hm => ?_⟩
  have h0 := (dyMod_facts hGc t m ω).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  unfold dyMod
  refine ciSup_le fun ⟨n, k⟩ => ?_
  simp only
  split_ifs with h
  · apply hrε
    · exact grid_le t _ k h.2.le
    · have hk : k / 2 ^ (n - m) ≤ 2 ^ m := by
        apply Nat.div_le_of_le_mul
        rw [← pow_add, Nat.sub_add_cancel h.1]; exact h.2.le
      exact grid_le t _ _ hk
    · have e : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' h.1]
      have := grid_dist t (2 ^ m) (2 ^ (n - m)) k (by positivity) (by positivity)
      rw [← e] at this
      refine this.trans_lt ?_
      have h2m : ((1 / 2 : ℝ)) ^ m ≤ (1 / 2) ^ m0 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have ht0 : (0 : ℝ) ≤ t := t.2
      have key : (t : ℝ) / (2 ^ m : ℝ) < r := by
        have : (t : ℝ) / 2 ^ m = (t : ℝ) * (1 / 2) ^ m := by
          rw [one_div, inv_pow, div_eq_mul_inv]
        rw [this]
        have h3 : (t : ℝ) * (1 / 2) ^ m ≤ ((t : ℝ) + 1) * (1 / 2) ^ m0 := by
          apply mul_le_mul (by linarith) h2m (by positivity) (by positivity)
        have h4 : ((t : ℝ) + 1) * (1 / 2) ^ m0 < r := by
          rw [lt_div_iff₀ (by positivity)] at hm0; linarith
        linarith
      have : ((t / ((2 ^ m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) / (2 ^ m : ℝ) := by push_cast; rfl
      exact_mod_cast (this ▸ key)
  · linarith


lemma qvSum_measurable {N : ℝ≥0 → Ω → ℝ} (hNm : ∀ t, Measurable (N t)) (s : ℝ≥0) (n : ℕ) :
    Measurable (qvSum N s n) := by
  unfold qvSum
  exact Finset.measurable_fun_sum _ fun k _ => ((hNm _).sub (hNm _)).pow_const 2

lemma wSum_measurable {G N : ℝ≥0 → Ω → ℝ} (hGm : ∀ t, Measurable (G t))
    (hNm : ∀ t, Measurable (N t)) (s : ℝ≥0) (n : ℕ) : Measurable (wSum G N s n) := by
  unfold wSum
  exact Finset.measurable_fun_sum _ fun k _ => (hGm _).mul (((hNm _).sub (hNm _)).pow_const 2)

/-- **Weighted quadratic variation**: if the uniform quadratic-variation sums of `N` converge in
probability to `Q`, then for a continuous integrand `G` the weighted dyadic sums
`∑ G(t_k) (ΔN_k)²` converge in probability to the pathwise Stieltjes integral `∫₀ᵗ G dQ`. -/
theorem wqv {P : Measure Ω} [IsProbabilityMeasure P] {N Q G L : ℝ≥0 → Ω → ℝ}
    (hNm : ∀ t, Measurable (N t)) (hGc : ∀ ω, Continuous (fun s => G s ω))
    (hGm : ∀ t, Measurable (G t)) (hQm : ∀ t, Measurable (Q t)) (hQ0 : ∀ ω, Q 0 ω = 0)
    (hqv : ∀ s, TendstoInMeasure P (fun n => qvSum N s n) atTop (Q s)) (t : ℝ≥0)
    (hL : ∀ ω, Tendsto (fun n => rsSum (fun s => G s ω) (fun s => Q s ω) t (2 ^ n)) atTop
      (𝓝 (L t ω))) :
    TendstoInMeasure P (fun n => wSum G N t (2 ^ n)) atTop (L t) := by
  classical
  set R : ℕ → Ω → ℝ := fun m ω => rsSum (fun s => G s ω) (fun s => Q s ω) t (2 ^ m) with hR
  have hRm : ∀ m, Measurable (R m) := fun m => by
    simp only [hR, rsSum]
    exact Finset.measurable_fun_sum _ fun k _ => (hGm _).mul ((hQm _).sub (hQm _))
  have hLm : Measurable (L t) := measurable_of_tendsto_metrizable hRm (tendsto_pi_nhds.mpr hL)
  set tm : ℕ → ℕ → ℝ≥0 := fun m j => (j : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0) with htm
  set Rmn : ℕ → ℕ → Ω → ℝ := fun m n ω => ∑ j ∈ range (2 ^ m), G (tm m j) ω *
    (qvSum N (((j : ℝ≥0) + 1) * t / ((2 ^ m : ℕ) : ℝ≥0)) ((j + 1) * 2 ^ (n - m)) ω -
      qvSum N (tm m j) (j * 2 ^ (n - m)) ω) with hRmn
  -- (F2) for fixed m, Rmn m n → R m as n → ∞
  have hF2 : ∀ m, TendstoInMeasure P (Rmn m) atTop (R m) := by
    intro m
    have hpow : Tendsto (fun n : ℕ => 2 ^ (n - m)) atTop atTop :=
      (tendsto_atTop_mono (fun _ => (Nat.lt_two_pow_self).le) tendsto_id).comp
        (tendsto_sub_atTop_nat m)
    have hR' : R m = fun ω => ∑ j ∈ range (2 ^ m), G (tm m j) ω *
        (Q (((j : ℝ≥0) + 1) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω - Q (tm m j) ω) := by
      funext ω; simp only [hR, rsSum, htm, Nat.cast_pow, Nat.cast_ofNat]
    rw [hR']
    refine tim_finset_sum _ fun j _ => ?_
    refine tim_mul_left _ (fun n => ?_) (hGm _).aestronglyMeasurable ?_
    · exact ((qvSum_measurable hNm _ _).sub (qvSum_measurable hNm _ _)).aestronglyMeasurable
    refine tim_sub ((hqv _).comp ((hpow.const_mul_atTop' (Nat.succ_pos j)))) ?_
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have e : tm m 0 = 0 := by simp [htm]
      have e2 : (fun n => qvSum N 0 (0 * 2 ^ (n - m))) = fun _ ω => (0 : ℝ) := by
        funext n ω; exact qvSum_zero N _ ω
      have e3 : Q 0 = fun _ => (0 : ℝ) := funext hQ0
      rw [e, e2, e3]
      exact tim_const (fun _ => (0 : ℝ))
    · exact (hqv _).comp (hpow.const_mul_atTop' hj)
  -- (F1) pathwise bound
  have hF1 : ∀ m n, m ≤ n → ∀ ω, |wSum G N t (2 ^ n) ω - Rmn m n ω| ≤
      dyMod G t m ω * qvSum N t (2 ^ n) ω := by
    intro m n hmn ω
    have e : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]
    have hblock := wSum_block G N t m (2 ^ (n - m)) (by positivity) ω
    rw [e] at hblock
    have hRe : Rmn m n ω = ∑ k ∈ range (2 ^ n),
        G (((k / 2 ^ (n - m) : ℕ) : ℝ≥0) * t / ((2 ^ m : ℕ) : ℝ≥0)) ω *
          (N (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω -
            N ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω) ^ 2 := by
      rw [hblock]
    rw [hRe]
    unfold wSum qvSum
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (N (((k : ℝ≥0) + 1) * t /
      ((2 ^ n : ℕ) : ℝ≥0)) ω - N ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω))]
    exact mul_le_mul_of_nonneg_right ((dyMod_facts hGc t m ω).1 n k hmn hk') (sq_nonneg _)
  -- ε-argument
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  set δ' : ℝ≥0∞ := δ / 5 with hδ'
  have hδ'0 : 0 < δ' := ENNReal.div_pos hδ.ne' (by norm_num)
  have hK : ∃ K : ℕ, P {ω | (K : ℝ) ≤ Q t ω} ≤ δ' := by
    have hanti : Antitone (fun K : ℕ => {ω | (K : ℝ) ≤ Q t ω}) := fun a b hab ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact le_trans (by exact_mod_cast hab) hω
    have h := tendsto_measure_iInter_atTop (μ := P)
      (fun K => (measurableSet_le measurable_const (hQm t)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ K : ℕ, {ω | (K : ℝ) ≤ Q t ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      exact exists_nat_gt (Q t ω)
    rw [hempty, measure_empty] at h
    exact ((ENNReal.tendsto_nhds_zero.mp h) δ' hδ'0).exists
  obtain ⟨K, hK⟩ := hK
  set K' : ℝ := (K : ℝ) + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  have hmod : TendstoInMeasure P (fun m => dyMod G t m) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun m => (dyMod_measurable hGm t m).aestronglyMeasurable)
      (ae_of_all _ fun ω => dyMod_tendsto hGc t ω)
  have hRL : TendstoInMeasure P R atTop (L t) :=
    tendstoInMeasure_of_tendsto_ae (fun m => (hRm m).aestronglyMeasurable) (ae_of_all _ hL)
  obtain ⟨m, hm1, hm2⟩ := ((eventually_small hmod (by positivity : 0 < ε / (3 * K')) hδ'0).and
    (eventually_small hRL (by positivity : 0 < ε / 3) hδ'0)).exists
  have hV : TendstoInMeasure P (fun n => qvSum N t (2 ^ n)) atTop (Q t) :=
    (hqv t).comp (tendsto_atTop_mono (fun _ => (Nat.lt_two_pow_self).le) tendsto_id)
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (((eventually_small (hF2 m) (by positivity : 0 < ε / 3) hδ'0).and
      (eventually_small hV one_pos hδ'0)).and (eventually_ge_atTop m))
  refine eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, hmn⟩ := hn0 n hn
  have hsub : {ω | ε ≤ dist (wSum G N t (2 ^ n) ω) (L t ω)} ⊆
      {ω | ε / (3 * K') ≤ |dyMod G t m ω - 0|} ∪ {ω | (K : ℝ) ≤ Q t ω} ∪
        {ω | 1 ≤ |qvSum N t (2 ^ n) ω - Q t ω|} ∪ {ω | ε / 3 ≤ |Rmn m n ω - R m ω|} ∪
          {ω | ε / 3 ≤ |R m ω - L t ω|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hcon
    have hd0 := (dyMod_facts hGc t m ω).2
    have hVn : qvSum N t (2 ^ n) ω ≤ K' := by
      have := (abs_lt.mp c3).2; linarith
    have hVn0 := qvSum_nonneg N t (2 ^ n) ω
    have hb := hF1 m n hmn ω
    rw [abs_of_nonneg hd0] at c1
    have hprod : dyMod G t m ω * qvSum N t (2 ^ n) ω ≤ ε / 3 := by
      calc dyMod G t m ω * qvSum N t (2 ^ n) ω ≤ ε / (3 * K') * K' :=
            mul_le_mul c1.le hVn hVn0 (by positivity)
        _ = ε / 3 := by field_simp
    have t1 := abs_sub_le (wSum G N t (2 ^ n) ω) (Rmn m n ω) (L t ω)
    have t2 := abs_sub_le (Rmn m n ω) (R m ω) (L t ω)
    linarith
  calc P {ω | ε ≤ dist (wSum G N t (2 ^ n) ω) (L t ω)}
      ≤ P ({ω | ε / (3 * K') ≤ |dyMod G t m ω - 0|} ∪ {ω | (K : ℝ) ≤ Q t ω} ∪
        {ω | 1 ≤ |qvSum N t (2 ^ n) ω - Q t ω|} ∪ {ω | ε / 3 ≤ |Rmn m n ω - R m ω|} ∪
          {ω | ε / 3 ≤ |R m ω - L t ω|}) := measure_mono hsub
    _ ≤ δ' + δ' + δ' + δ' + δ' := by
        refine (measure_union_le _ _).trans (add_le_add ?_ hm2)
        refine (measure_union_le _ _).trans (add_le_add ?_ h1)
        refine (measure_union_le _ _).trans (add_le_add ?_ h2)
        exact (measure_union_le _ _).trans (add_le_add hm1 hK)
    _ = δ := by
        rw [hδ', ← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]
        have : δ + δ + δ + δ + δ = 5 * δ := by ring
        rw [this, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

end EthierKurtz.ItoAux


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N Q G L : ℝ≥0 → Ω → ℝ)
    (hNm : ∀ t, Measurable (N t)) (hGc : ∀ ω, Continuous (fun s => G s ω))
    (hGm : ∀ t, Measurable (G t)) (hQm : ∀ t, Measurable (Q t)) (hQ0 : ∀ ω, Q 0 ω = 0)
    (hqv : ∀ s : ℝ≥0, TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => ∑ k ∈ Finset.range n,
      (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2) atTop (Q s))
    (t : ℝ≥0)
    (hL : ∀ ω, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 ^ n),
      G ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω *
        (Q (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω - Q ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω))
      atTop (𝓝 (L t ω))) :
    TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => ∑ k ∈ Finset.range (2 ^ n),
      G ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω *
        (N (((k : ℝ≥0) + 1) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω -
          N ((k : ℝ≥0) * t / ((2 ^ n : ℕ) : ℝ≥0)) ω) ^ 2) atTop (L t) :=
  EthierKurtz.ItoAux.wqv hNm hGc hGm hQm hQ0 hqv t hL
