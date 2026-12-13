-- Prove2me | solution 1 for SqueezeSense.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:19:00.882523+00:00
-- url     : https://prove2.me/submissions/21983eea-1a64-4bc3-b11f-d9d1f00eafcf

import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory SqueezeSense

namespace SqueezeSense.ProductShift

variable {X : Type} [MeasurableSpace X]

private lemma ediff_meas {f g : X → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ediff (f x) (g x)) :=
  (hf.sub hg).add (hg.sub hf)

private lemma sub_lintegral_le (μ : Measure X) (f g : X → ENNReal) (hg : Measurable g) :
    (∫⁻ x, f x ∂μ) - (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x - g x ∂μ := by
  rw [tsub_le_iff_right, ← lintegral_add_right _ hg]
  exact lintegral_mono fun _ => le_tsub_add

private lemma ediff_lintegral_le (μ : Measure X) (f g : X → ENNReal)
    (hf : Measurable f) (hg : Measurable g) :
    ediff (∫⁻ x, f x ∂μ) (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, ediff (f x) (g x) ∂μ := by
  unfold ediff
  rw [lintegral_add_left (show Measurable (fun x => f x - g x) from hf.sub hg)]
  exact add_le_add (sub_lintegral_le μ f g hg) (sub_lintegral_le μ g f hf)

private noncomputable def gap (f g : E2 → ENNReal) : ENNReal :=
  ∫⁻ y, ediff (f y) (g y)

private lemma gap_triangle {f g h : E2 → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    gap f h ≤ gap f g + gap g h := by
  unfold gap
  rw [← lintegral_add_left (ediff_meas hf hg)]
  apply lintegral_mono
  intro y
  unfold ediff
  refine (add_le_add (tsub_le_tsub_add_tsub (b := g y))
    (tsub_le_tsub_add_tsub (b := g y))).trans_eq ?_
  ac_rfl

/-- Mixing both densities against the same random translation contracts their L¹ gap. -/
private lemma gap_shift (μ : Measure X) [IsProbabilityMeasure μ] (u : X → E2)
    (hu : Measurable u) {f g : E2 → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    gap (fun y => ∫⁻ x, f (y - u x) ∂μ) (fun y => ∫⁻ x, g (y - u x) ∂μ) ≤ gap f g := by
  unfold gap
  refine (lintegral_mono (fun y => ediff_lintegral_le μ (fun x => f (y - u x))
    (fun x => g (y - u x)) (hf.comp (measurable_const.sub hu))
      (hg.comp (measurable_const.sub hu)))).trans_eq ?_
  have hm : Measurable (fun p : E2 × X => ediff (f (p.1 - u p.2)) (g (p.1 - u p.2))) :=
    (ediff_meas hf hg).comp (measurable_fst.sub (hu.comp measurable_snd))
  rw [lintegral_lintegral_swap (f := fun y x => ediff (f (y - u x)) (g (y - u x)))
    hm.aemeasurable]
  have ht (x : X) : (∫⁻ y, ediff (f (y - u x)) (g (y - u x))) =
      ∫⁻ y, ediff (f y) (g y) :=
    lintegral_sub_right_eq_self (fun y => ediff (f y) (g y)) (u x)
  simp only [ht, lintegral_const, measure_univ, mul_one]

private noncomputable def mixture (v : ℝ) (u : X → E2) (μ : Measure X) (y : E2) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (g2 (u x) v y) ∂μ

private lemma kernel_meas (v : ℝ) {u w : X → E2} (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun x => ENNReal.ofReal (g2 (u x) v (w x))) := by
  unfold g2
  apply Measurable.ennreal_ofReal
  fun_prop

private lemma mixture_meas (v : ℝ) {u : X → E2} (hu : Measurable u)
    (μ : Measure X) [SFinite μ] : Measurable (mixture v u μ) := by
  unfold mixture
  apply Measurable.lintegral_prod_right
  exact kernel_meas v (hu.comp measurable_snd) measurable_fst

variable {τ : ℕ}

private noncomputable def total (u : Fin τ → X → E2) (x : Fin τ → X) : E2 :=
  ∑ j, u j (x j)

private lemma total_meas {u : Fin τ → X → E2} (hu : ∀ j, Measurable (u j)) :
    Measurable (total u) := by
  unfold total
  exact Finset.measurable_sum _ (fun j _ => (hu j).comp (measurable_pi_apply j))

omit [MeasurableSpace X] in
private lemma total_update (u : Fin τ → X → E2) (x : Fin τ → X) (i : Fin τ) (m : X) :
    total u (Function.update x i m) =
      (∑ j ∈ Finset.univ.erase i, u j (x j)) + u i m := by
  unfold total
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Integrating out a selected block yields its own density translated by the sum
of the remaining blocks. -/
private lemma split_mixture (v : ℝ) {u : Fin τ → X → E2} (hu : ∀ j, Measurable (u j))
    (μ : Fin τ → Measure X) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin τ) (x₀ : Fin τ → X) :
    mixture v (total u) (Measure.pi μ) =
      fun y => ∫⁻ x, mixture v (u i) (μ i)
        (y - ∑ j ∈ Finset.univ.erase i, u j (Function.updateFinset x₀ (Finset.univ.erase i) x j))
          ∂Measure.pi (fun j : Finset.univ.erase i => μ j) := by
  funext y
  unfold mixture
  rw [lintegral_eq_lmarginal_univ x₀, lmarginal_erase' _
    (kernel_meas v (total_meas hu) measurable_const) (Finset.mem_univ i)]
  unfold lmarginal
  simp only [total_update, g2, sub_add_eq_sub_sub]

private lemma gap_coordinate [Nonempty X] (v : ℝ) {u : Fin τ → X → E2}
    (hu : ∀ j, Measurable (u j)) (μ ν : Fin τ → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : Fin τ) (same : ∀ j, j ≠ i → μ j = ν j) :
    gap (mixture v (total u) (Measure.pi μ)) (mixture v (total u) (Measure.pi ν)) ≤
      gap (mixture v (u i) (μ i)) (mixture v (u i) (ν i)) := by
  let s := Finset.univ.erase i
  let x₀ : Fin τ → X := fun _ => Classical.arbitrary X
  have eq : (fun j : s => μ j) = (fun j : s => ν j) := by
    funext j
    exact same j (Finset.mem_erase.mp j.property).1
  rw [split_mixture v hu μ i x₀, split_mixture v hu ν i x₀, eq]
  apply gap_shift _ _ _ (mixture_meas v (hu i) (μ i)) (mixture_meas v (hu i) (ν i))
  exact Finset.measurable_sum _ (fun j _ => (hu j).comp
    ((measurable_pi_apply j).comp (measurable_updateFinset (s := s) (x := x₀))))

/-- Replace the block distributions one at a time. The conditional law of the
other blocks is shared by the two adjacent products. -/
private lemma gap_product [Nonempty X] (v : ℝ) {u : Fin τ → X → E2}
    (hu : ∀ j, Measurable (u j)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    gap (mixture v (total u) (Measure.pi fun _ => μ))
      (mixture v (total u) (Measure.pi fun _ => ν)) ≤
      ∑ i, gap (mixture v (u i) μ) (mixture v (u i) ν) := by
  let ρ (s : Finset (Fin τ)) (i : Fin τ) := if i ∈ s then μ else ν
  have (s : Finset (Fin τ)) : ∀ i, IsProbabilityMeasure (ρ s i) := by
    intro i
    unfold ρ
    split <;> infer_instance
  have H (s : Finset (Fin τ)) : gap (mixture v (total u) (Measure.pi (ρ s)))
      (mixture v (total u) (Measure.pi fun _ => ν)) ≤
      ∑ i ∈ s, gap (mixture v (u i) μ) (mixture v (u i) ν) := by
    induction s using Finset.induction with
    | empty => simp [ρ, gap, ediff]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hstep := gap_coordinate v hu (ρ (insert i s)) (ρ s) i
        (fun j hj => by simp [ρ, hj])
      refine (gap_triangle (mixture_meas v (total_meas hu) _)
        (mixture_meas v (total_meas hu) (Measure.pi (ρ s)))).trans (add_le_add ?_ ih)
      simpa [ρ, hi] using hstep
  simpa [ρ] using H Finset.univ

variable {T : ℕ}

private lemma vec_meas (a b : Fin T → ℝ) :
    Measurable (fun m => vec2 (a ⬝ᵥ m) (b ⬝ᵥ m)) := by
  apply Continuous.measurable
  unfold vec2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun m => a ⬝ᵥ m)
    unfold dotProduct
    fun_prop
  · change Continuous (fun m => b ⬝ᵥ m)
    unfold dotProduct
    fun_prop

private lemma vec_total (a b : Fin τ → Fin T → ℝ) :
    total (fun i m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) =
      fun ms => vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i) := by
  funext ms
  unfold total
  induction (Finset.univ : Finset (Fin τ)) using Finset.induction with
  | empty => ext j; fin_cases j <;> simp [vec2]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    ext j
    fin_cases j <;> simp [vec2]

private lemma avg_le (F : (Fin T → Bool) → ENNReal)
    (D : Fin τ → (Fin T → Bool) → ENNReal) (B : ENNReal)
    (hF : ∀ s, F s ≤ ∑ i, D i s)
    (hD : ∀ i, avgNonzero (fun s => (1 / 2 : ENNReal) * D i s) ≤ B) :
    avgNonzero (fun s => (1 / 2 : ENNReal) * F s) ≤ τ * B := by
  calc
    _ ≤ avgNonzero (fun s => (1 / 2 : ENNReal) * ∑ i, D i s) := by
      unfold avgNonzero
      apply ENNReal.div_le_div_right
      exact Finset.sum_le_sum fun s _ => mul_le_mul_right (hF s) _
    _ = ∑ i, avgNonzero (fun s => (1 / 2 : ENNReal) * D i s) := by
      simp only [avgNonzero, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ _i : Fin τ, B := Finset.sum_le_sum fun i _ => hD i
    _ = τ * B := by simp [nsmul_eq_mul]

end SqueezeSense.ProductShift

open SqueezeSense.ProductShift

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (q : (Fin T → Bool) → ProbabilityMeasure (Fin T → ℝ)) (τ : ℕ) (hτ : 1 ≤ τ)
    (a b : Fin τ → Fin T → ℝ) (hab : ∀ i j, a i j ^ 2 + b i j ^ 2 ≤ 1) :
    avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
        ediff
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ => ((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
          (∫⁻ ms, ENNReal.ofReal (g2 (vec2 (∑ i, a i ⬝ᵥ ms i) (∑ i, b i ⬝ᵥ ms i)) (vz z) y)
            ∂(Measure.pi fun _ : Fin τ =>
              ((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))) ≤
      (τ : ENNReal) *
        ⨆ (a' : Fin T → ℝ) (b' : Fin T → ℝ) (_ : ∀ j, a' j ^ 2 + b' j ^ 2 ≤ 1),
          avgNonzero (T := T) (fun s => (1 / 2 : ENNReal) * ∫⁻ y : E2,
            ediff
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q s : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ)))
              (∫⁻ m, ENNReal.ofReal (g2 (vec2 (a' ⬝ᵥ m) (b' ⬝ᵥ m)) (vz z) y)
                ∂((q (zeroStr T) : ProbabilityMeasure (Fin T → ℝ)) : Measure (Fin T → ℝ))))
    := by
  -- Contraction uses only that each input law has total mass one.
  have _domain := And.intro hT (And.intro hz hτ)
  let D (i : Fin τ) (s : Fin T → Bool) :=
    gap (mixture (vz z) (fun m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) (q s))
      (mixture (vz z) (fun m => vec2 (a i ⬝ᵥ m) (b i ⬝ᵥ m)) (q (zeroStr T)))
  apply avg_le _ D
  · intro s
    have H := gap_product (vz z) (fun i => vec_meas (a i) (b i)) (q s) (q (zeroStr T))
    rw [vec_total] at H
    exact H
  · intro i
    exact le_iSup_of_le (a i) (le_iSup_of_le (b i) (le_iSup_of_le (hab i) le_rfl))
