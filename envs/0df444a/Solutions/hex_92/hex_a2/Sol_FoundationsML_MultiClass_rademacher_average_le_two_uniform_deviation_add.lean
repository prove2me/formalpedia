-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_average_le_two_uniform_deviation_add
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:33:50.761134+00:00
-- url     : https://prove2.me/submissions/bbd69686-9840-4a2f-934c-19688c4e4c48

import Mathlib
import Theorems.hex_81.hex_09.Thm_FoundationsML_MultiClass_rademacher_average_abs_le_root_mean_square

open MeasureTheory ProbabilityTheory Finset

namespace KPDSAux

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

lemma abs_iSup_le {ι : Type} [Nonempty ι] (v : ι → ℝ) (C : ℝ) (hv : ∀ j, |v j| ≤ C) :
    |⨆ j, v j| ≤ C := by
  have hb : BddAbove (Set.range v) := ⟨C, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hv j)⟩
  rw [abs_le]; constructor
  · have j := Classical.arbitrary ι
    exact (neg_le.1 ((neg_le_abs (v j)).trans (hv j))).trans (le_ciSup hb j) |>.trans' le_rfl
  · exact ciSup_le fun j => (le_abs_self _).trans (hv j)

lemma abs_avg_le {n : ℕ} (hn : 0 < n) (σ : Fin n → Bool) (v : Fin n → ℝ) (C : ℝ)
    (hv : ∀ i, |v i| ≤ C) :
    |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * v i| ≤ C := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [abs_mul, abs_of_pos (one_div_pos.2 hn')]
  calc 1 / (n : ℝ) * |∑ i, (if σ i then (1 : ℝ) else -1) * v i|
      ≤ 1 / (n : ℝ) * ∑ _i : Fin n, C := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun i _ => ?_)) (by positivity)
        rw [abs_mul]; split_ifs <;> simp [hv i]
    _ = C := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end KPDSAux

open KPDSAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hFb : ∀ j x, |F j x| ≤ M) (n : ℕ) (hn : 0 < n) :
    ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * ∫ X, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|
          ∂(Measure.pi fun _ : Fin n => P) +
        M / Real.sqrt n := by
  classical
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => P with hμ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- expectations of coordinates
  have hcoord : ∀ j (i : Fin n), ∫ X, F j (X i) ∂μ = ∫ x, F j x ∂P := by
    intro j i
    have hmp := measurePreserving_eval (fun _ : Fin n => P) i
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (hFm j).aestronglyMeasurable]
  have hPF : ∀ j, |∫ x, F j x ∂P| ≤ M := by
    intro j
    have := norm_integral_le_of_norm_le_const (μ := P) (f := F j) (C := M)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb j x)
    simpa [Real.norm_eq_abs] using this
  have hFint : ∀ j, Integrable (F j) P := fun j =>
    Integrable.of_bound (hFm j).aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hFb j x)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hPF (Classical.arbitrary ι))
  have hpair : ∀ (σ : Fin n → Bool) (j : ι) (X X' : Fin n → S),
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - F j (X' i))| ≤ 2 * M :=
    fun σ j X X' => abs_avg_le hn σ _ _ fun i => (abs_sub _ _).trans (by linarith [hFb j (X i), hFb j (X' i)])
  -- the deviation and its ghost-sample analogues
  let Δ : (Fin n → S) → ℝ := fun X => ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|
  have hdevb : ∀ j (X : Fin n → S), |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P| ≤ 2 * M := by
    intro j X
    have h1 : |(1 / (n : ℝ)) * ∑ i, F j (X i)| ≤ M := by
      have := abs_avg_le hn (fun _ => true) (F j ∘ X) M fun i => hFb j (X i)
      simpa using this
    rw [abs_le] at h1 ⊢; have := abs_le.1 (hPF j); constructor <;> linarith
  have hΔm : Measurable Δ := by
    refine Measurable.iSup fun j => ?_
    refine ((measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).sub measurable_const).abs
    exact (hFm j).comp (measurable_pi_apply i)
  have hΔb : ∀ X, |Δ X| ≤ 2 * M := fun X => abs_iSup_le _ _ fun j => by rw [abs_abs]; exact hdevb j X
  have hΔint : Integrable Δ μ := Integrable.of_bound hΔm.aestronglyMeasurable (2 * M)
    (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hΔb X)
  let A : (Fin n → Bool) → (Fin n → S) → ℝ := fun σ X => ⨆ j : ι,
    |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - ∫ x, F j x ∂P)|
  let B : (Fin n → Bool) → (Fin n → S) × (Fin n → S) → ℝ := fun σ Z => ⨆ j : ι,
    |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (Z.1 i) - F j (Z.2 i))|
  have hAm : ∀ σ, Measurable (A σ) := by
    intro σ
    refine Measurable.iSup fun j => ?_
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).abs
    exact measurable_const.mul (((hFm j).comp (measurable_pi_apply i)).sub measurable_const)
  have hAb : ∀ σ X, |A σ X| ≤ 2 * M := fun σ X => abs_iSup_le _ _ fun j => by
    rw [abs_abs]; exact abs_avg_le hn σ _ _ fun i => (abs_sub _ _).trans
      (by linarith [hFb j (X i), hPF j])
  have hAint : ∀ σ, Integrable (A σ) μ := fun σ => Integrable.of_bound (hAm σ).aestronglyMeasurable
    (2 * M) (ae_of_all _ fun X => by rw [Real.norm_eq_abs]; exact hAb σ X)
  have hBm : ∀ σ, Measurable (B σ) := by
    intro σ
    refine Measurable.iSup fun j => ?_
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).abs
    exact measurable_const.mul (((hFm j).comp ((measurable_pi_apply i).comp measurable_fst)).sub
      ((hFm j).comp ((measurable_pi_apply i).comp measurable_snd)))
  have hBb : ∀ σ Z, |B σ Z| ≤ 2 * M := fun σ Z => abs_iSup_le _ _ fun j => by
    rw [abs_abs]; exact hpair σ j Z.1 Z.2
  have hBint : ∀ σ, Integrable (B σ) (μ.prod μ) := fun σ => Integrable.of_bound
    (hBm σ).aestronglyMeasurable (2 * M) (ae_of_all _ fun Z => by rw [Real.norm_eq_abs]; exact hBb σ Z)
  -- Step 1: A σ X ≤ E_{X'} B σ (X, X')
  have hstep1 : ∀ σ X, A σ X ≤ ∫ X', B σ (X, X') ∂μ := by
    intro σ X
    have hint : Integrable (fun X' => B σ (X, X')) μ := Integrable.of_bound
      ((hBm σ).comp measurable_prodMk_left).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun X' => by rw [Real.norm_eq_abs]; exact hBb σ _)
    refine ciSup_le fun j => ?_
    have hfi : Integrable (fun X' : Fin n → S => (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        (F j (X i) - F j (X' i))) μ := by
      refine Integrable.const_mul (integrable_finsetSum _ fun i _ => ?_) _
      refine Integrable.const_mul ((integrable_const _).sub ?_) _
      exact Integrable.of_bound ((hFm j).comp (measurable_pi_apply i)).aestronglyMeasurable M
        (ae_of_all _ fun X' => by rw [Real.norm_eq_abs]; exact hFb j _)
    have he : (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - ∫ x, F j x ∂P) =
        ∫ X', (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - F j (X' i)) ∂μ := by
      rw [integral_const_mul, integral_finsetSum]
      · congr 1; refine sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_sub (integrable_const _), integral_const, hcoord]
        · simp
        · exact Integrable.of_bound ((hFm j).comp (measurable_pi_apply i)).aestronglyMeasurable M
            (ae_of_all _ fun X' => by rw [Real.norm_eq_abs]; exact hFb j _)
      · intro i _
        refine Integrable.const_mul ((integrable_const _).sub ?_) _
        exact Integrable.of_bound ((hFm j).comp (measurable_pi_apply i)).aestronglyMeasurable M
          (ae_of_all _ fun X' => by rw [Real.norm_eq_abs]; exact hFb j _)
    rw [he]
    refine (abs_integral_le_integral_abs).trans (integral_mono hfi.abs hint fun X' => ?_)
    have hbdd : BddAbove (Set.range fun j : ι =>
        |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - F j (X' i))|) :=
      ⟨2 * M, by rintro _ ⟨k, rfl⟩; exact hpair σ k X X'⟩
    exact le_ciSup hbdd j
  -- Step 2: E A σ ≤ E_{prod} B σ = E_{prod} B 1 ≤ 2 E Δ
  have hstep2 : ∀ σ, ∫ X, A σ X ∂μ ≤ 2 * ∫ X, Δ X ∂μ := by
    intro σ
    have h1 : ∫ X, A σ X ∂μ ≤ ∫ Z, B σ Z ∂(μ.prod μ) := by
      rw [integral_prod _ (hBint σ)]
      exact integral_mono (hAint σ) (hBint σ).integral_prod_left (hstep1 σ)
    have hsw : ∀ Z, B σ Z = B (fun _ => true) (swapT σ Z) := by
      intro Z
      simp only [B]
      congr 1; funext j; congr 2
      refine sum_congr rfl fun i _ => ?_
      cases h : σ i <;> simp [swapT, h]
    have h2 : ∫ Z, B σ Z ∂(μ.prod μ) = ∫ Z, B (fun _ => true) Z ∂(μ.prod μ) := by
      simp_rw [hsw]
      have hmp := swapT_mp P σ
      rw [← hμ] at hmp
      conv_rhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable (hBm _).aestronglyMeasurable]
    have h3 : ∀ Z, B (fun _ => true) Z ≤ Δ Z.1 + Δ Z.2 := by
      intro Z
      have hb1 : BddAbove (Set.range fun j : ι =>
          |(1 / (n : ℝ)) * ∑ i, F j (Z.1 i) - ∫ x, F j x ∂P|) :=
        ⟨2 * M, by rintro _ ⟨k, rfl⟩; exact hdevb k _⟩
      have hb2 : BddAbove (Set.range fun j : ι =>
          |(1 / (n : ℝ)) * ∑ i, F j (Z.2 i) - ∫ x, F j x ∂P|) :=
        ⟨2 * M, by rintro _ ⟨k, rfl⟩; exact hdevb k _⟩
      refine ciSup_le fun j => ?_
      have e : (1 / (n : ℝ)) * ∑ i, (if (fun _ : Fin n => true) i then (1 : ℝ) else -1) *
          (F j (Z.1 i) - F j (Z.2 i)) = ((1 / (n : ℝ)) * ∑ i, F j (Z.1 i) - ∫ x, F j x ∂P) -
            ((1 / (n : ℝ)) * ∑ i, F j (Z.2 i) - ∫ x, F j x ∂P) := by
        simp only [if_true, one_mul, sum_sub_distrib]; ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add (le_ciSup hb1 j) (le_ciSup hb2 j))
    have hΔ1 : Integrable (fun Z : (Fin n → S) × (Fin n → S) => Δ Z.1) (μ.prod μ) :=
      hΔint.comp_fst μ
    have hΔ2 : Integrable (fun Z : (Fin n → S) × (Fin n → S) => Δ Z.2) (μ.prod μ) :=
      hΔint.comp_snd μ
    have h4 : ∫ Z, B (fun _ => true) Z ∂(μ.prod μ) ≤ 2 * ∫ X, Δ X ∂μ := by
      refine (integral_mono (hBint _) (hΔ1.add hΔ2) h3).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      rw [integral_add hΔ1 hΔ2, integral_fun_fst, integral_fun_snd]
      simp; ring
    linarith
  -- Step 3: decompose the Rademacher sums
  have hdec : ∀ σ X, (⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|) ≤
      A σ X + M * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1| := by
    intro σ X
    have hk : ∀ k : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        (F k (X i) - ∫ x, F k x ∂P)| ≤ 2 * M := fun k =>
      abs_avg_le hn σ _ _ fun i => (abs_sub _ _).trans (by linarith [hFb k (X i), hPF k])
    have hbdd : BddAbove (Set.range fun j : ι =>
        |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - ∫ x, F j x ∂P)|) :=
      ⟨2 * M, by rintro _ ⟨k, rfl⟩; exact hk k⟩
    refine ciSup_le fun j => ?_
    have e : (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i) =
        (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (F j (X i) - ∫ x, F j x ∂P) +
          (∫ x, F j x ∂P) * ((1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1) := by
      simp only [mul_sub, sum_sub_distrib, mul_one, ← sum_mul, ← mul_sum]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (le_ciSup hbdd j) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hPF j) (abs_nonneg _)
  have hKPK := FoundationsML.MultiClass.rademacher_average_abs_le_root_mean_square n hn
    (fun _ => 1)
  have hKPK' : (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
      |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1| ≤ 1 / Real.sqrt n := by
    rw [← one_div]
    refine hKPK.trans (le_of_eq ?_)
    simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [show (1 / (n : ℝ)) * n = 1 by field_simp, Real.sqrt_one, mul_one]
  -- assemble
  have hlhs_int : Integrable (fun X : Fin n → S => (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
      (A σ X + M * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|)) μ :=
    Integrable.const_mul (integrable_finsetSum _ fun σ _ => (hAint σ).add (integrable_const _)) _
  have hlhs_m : AEStronglyMeasurable (fun X : Fin n → S => (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
      ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|) μ := by
    refine (measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)).aestronglyMeasurable
    refine Measurable.iSup fun j => ?_
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).abs
    exact measurable_const.mul ((hFm j).comp (measurable_pi_apply i))
  calc ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)| ∂μ
      ≤ ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          (A σ X + M * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun X => ?_) hlhs_int (ae_of_all _ fun X => ?_)
        · exact mul_nonneg (by positivity) (sum_nonneg fun σ _ =>
            Real.iSup_nonneg fun j => abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hdec σ X) (by positivity)
    _ = (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          ((∫ X, A σ X ∂μ) + M * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) := by
        rw [integral_const_mul, integral_finsetSum]
        · congr 1; refine sum_congr rfl fun σ _ => ?_
          rw [integral_add (hAint σ) (integrable_const _), integral_const]; simp
        · intro σ _; exact (hAint σ).add (integrable_const _)
    _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          (2 * (∫ X, Δ X ∂μ) + M * |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) := by
        gcongr with σ; exact hstep2 σ
    _ = 2 * (∫ X, Δ X ∂μ) + M * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * 1|) := by
        rw [sum_add_distrib, ← mul_sum (s := univ) (a := M)]
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; field_simp
    _ ≤ 2 * (∫ X, Δ X ∂μ) + M / Real.sqrt n := by
        have := mul_le_mul_of_nonneg_left hKPK' hM
        rw [mul_one_div] at this; linarith
