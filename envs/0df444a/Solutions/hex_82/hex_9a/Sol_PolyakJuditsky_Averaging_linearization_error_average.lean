-- Prove2me | solution 1 for PolyakJuditsky.Averaging.linearization_error_average
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:15:09.168069+00:00
-- url     : https://prove2.me/submissions/9f707805-2ca5-4892-9486-82175a7d09b5

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions
import Theorems.hex_c1.hex_85.Thm_PolyakJuditsky_Averaging_lemma2_representation
import Theorems.hex_7b.hex_c7.Thm_DurrettProbability_kronecker_lemma
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJ_F3
open PolyakJuditsky.Averaging
theorem matApply_norm_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖matApply M v‖ ≤ matNorm M * ‖v‖ := by
  show ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖v‖
  exact ContinuousLinearMap.le_opNorm _ _
theorem matApply_sub {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v w : EuclideanSpace ℝ (Fin N)) :
    matApply M (v - w) = matApply M v - matApply M w := map_sub _ _ _
theorem matApply_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    matApply M 0 = 0 := map_zero _
theorem detIterate_congr_gamma {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (γ γ' : ℕ → ℝ)
    (hγ : ∀ t, γ' (t + 1) = γ (t + 1))
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : ℕ → EuclideanSpace ℝ (Fin N)) : ∀ t, detIterate x₀ γ' R ξ t = detIterate x₀ γ R ξ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show detIterate x₀ γ' R ξ t - γ' (t + 1) • (R (detIterate x₀ γ' R ξ t) + ξ (t + 1)) =
      detIterate x₀ γ R ξ t - γ (t + 1) • (R (detIterate x₀ γ R ξ t) + ξ (t + 1))
    rw [ih, hγ]
theorem diff_eq {N : ℕ} (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : ℕ → EuclideanSpace ℝ (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) :
    ∀ t, detIterate (x₀ - xstar) γ (matApply G) ξ t - (detIterate x₀ γ R ξ t - xstar) =
      detIterate 0 γ (matApply G)
        (fun s => matApply G (detIterate x₀ γ R ξ (s - 1) - xstar) - R (detIterate x₀ γ R ξ (s - 1))) t := by
  intro t
  induction t with
  | zero => show (x₀ - xstar) - (x₀ - xstar) = 0; exact sub_self _
  | succ t ih =>
    show (detIterate (x₀ - xstar) γ (matApply G) ξ t - γ (t + 1) •
        (matApply G (detIterate (x₀ - xstar) γ (matApply G) ξ t) + ξ (t + 1))) -
        ((detIterate x₀ γ R ξ t - γ (t + 1) • (R (detIterate x₀ γ R ξ t) + ξ (t + 1))) - xstar) =
      detIterate 0 γ (matApply G)
        (fun s => matApply G (detIterate x₀ γ R ξ (s - 1) - xstar) - R (detIterate x₀ γ R ξ (s - 1))) t
        - γ (t + 1) • (matApply G (detIterate 0 γ (matApply G)
        (fun s => matApply G (detIterate x₀ γ R ξ (s - 1) - xstar) - R (detIterate x₀ γ R ξ (s - 1))) t)
        + (matApply G (detIterate x₀ γ R ξ (t + 1 - 1) - xstar) - R (detIterate x₀ γ R ξ (t + 1 - 1))))
    rw [← ih]
    simp only [Nat.add_sub_cancel, matApply_sub, smul_sub, smul_add]
    abel
theorem avg_diff_eq {N : ℕ} (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : ℕ → EuclideanSpace ℝ (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    Real.sqrt t • (detAverage (x₀ - xstar) γ (matApply G) ξ t - (detAverage x₀ γ R ξ t - xstar)) =
      Real.sqrt t • detAverage 0 γ (matApply G)
        (fun s => matApply G (detIterate x₀ γ R ξ (s - 1) - xstar) - R (detIterate x₀ γ R ξ (s - 1))) t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  congr 1
  unfold detAverage
  have htr : ((t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, xstar) = xstar := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_smul]
  rw [← Finset.sum_congr rfl (fun i _ => diff_eq x₀ xstar γ R ξ G i)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, smul_sub, smul_sub, htr]
theorem sqrt_inv_le {t : ℕ} (ht : 1 ≤ t) :
    (Real.sqrt t)⁻¹ ≤ Real.sqrt 2 * (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h1 h2, one_mul, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)
theorem kron_sqrt (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable (fun i : ℕ => a i * ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun t : ℕ => (Real.sqrt t)⁻¹ * ∑ i ∈ Finset.range t, a i) atTop (𝓝 0) := by
  have hk := DurrettProbability.kronecker_lemma (fun n => Real.sqrt ((n : ℝ) + 1)) a
    (fun n => Real.sqrt_pos.2 (by positivity))
    (fun m n hmn => Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmn 1))
    (by
      have : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact Real.tendsto_sqrt_atTop.comp this)
    ⟨∑' i, a i * ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)), by
      have := hs.hasSum.tendsto_sum_nat
      refine this.congr (fun N => Finset.sum_congr rfl (fun i _ => ?_))
      show a i * ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = a i / Real.sqrt ((i : ℝ) + 1)
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      push_cast; rfl⟩
  have h2 : Tendsto (fun t : ℕ => Real.sqrt 2 * ((∑ m ∈ Finset.range t, a m) / Real.sqrt ((t : ℝ) + 1)))
      atTop (𝓝 0) := by simpa using hk.const_mul (Real.sqrt 2)
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h2
  · exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun i _ => ha i)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hS : 0 ≤ ∑ m ∈ Finset.range t, a m := Finset.sum_nonneg fun i _ => ha i
    calc (Real.sqrt t)⁻¹ * ∑ i ∈ Finset.range t, a i
        ≤ (Real.sqrt 2 * (Real.sqrt ((t : ℝ) + 1))⁻¹) * ∑ i ∈ Finset.range t, a i :=
          mul_le_mul_of_nonneg_right (sqrt_inv_le ht) hS
      _ = _ := by rw [div_eq_mul_inv]; ring
end PJ_F3
open PolyakJuditsky.Averaging PJ_F3 in
theorem solution {N : ℕ} (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : ℕ → EuclideanSpace ℝ (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hG : EigenRePos G) (hγ : StepCondition4 γ)
    (hlin : ∃ K₁ ε : ℝ, 0 < ε ∧ ∀ x, ‖x - xstar‖ ≤ ε →
      ‖R x - matApply G (x - xstar)‖ ≤ K₁ * ‖x - xstar‖ ^ (1 + lam))
    (hconv : Tendsto (detIterate x₀ γ R ξ) atTop (𝓝 xstar))
    (hsum : Summable (fun t : ℕ => ‖detIterate x₀ γ R ξ t - xstar‖ ^ (1 + lam) *
      ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun t : ℕ => Real.sqrt t • (detAverage (x₀ - xstar) γ (matApply G) ξ t
      - (detAverage x₀ γ R ξ t - xstar))) atTop (𝓝 0) := by
  obtain ⟨K₁, ε, hε, hK₁⟩ := hlin
  set x := detIterate x₀ γ R ξ with hxdef
  set η : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun s => matApply G (x (s - 1) - xstar) - R (x (s - 1)) with hηdef
  set γ' : ℕ → ℝ := fun t => if t = 0 then 1 else γ t with hγ'def
  have hγ'succ : ∀ t, γ' (t + 1) = γ (t + 1) := fun t => by simp [hγ'def]
  have hγ'pos : ∀ t, 0 < γ' t := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [hγ'def]
    · simp only [hγ'def, if_neg ht.ne']; exact hγ.1 t ht
  have hγ'4 : StepCondition4 γ' := by
    refine ⟨fun t ht => hγ'pos t, ?_, ?_⟩
    · refine (tendsto_add_atTop_iff_nat 1).1 ?_
      have := (tendsto_add_atTop_iff_nat 1).2 hγ.2.1
      exact this.congr (fun t => (hγ'succ t).symm)
    · have h := hγ.2.2
      refine h.congr' ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with t ht
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [hγ'succ, show s + 1 + 1 = (s + 1) + 1 from rfl, hγ'succ]
      · filter_upwards [eventually_ge_atTop 1] with t ht
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [hγ'succ]
  obtain ⟨hrep, K, hKα, hKw, -⟩ := lemma2_representation G γ' hG hγ'pos hγ'4 0 η
  set b : ℕ → ℝ := fun i => ‖R (x i) - matApply G (x i - xstar)‖ with hbdef
  have hb0 : ∀ i, 0 ≤ b i := fun i => norm_nonneg _
  set C : ℝ := matNorm G⁻¹ + |K| with hCdef
  have hC0 : 0 ≤ C := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hηb : ∀ j, 1 ≤ j → ‖η j‖ = b (j - 1) := by
    intro j hj
    simp only [hηdef, hbdef]
    rw [← norm_neg]; congr 1; abel
  have hbound : ∀ t : ℕ, 1 ≤ t → ‖Real.sqrt t • (detAverage (x₀ - xstar) γ (matApply G) ξ t
      - (detAverage x₀ γ R ξ t - xstar))‖ ≤ C * ((Real.sqrt t)⁻¹ * ∑ i ∈ Finset.range t, b i) := by
    intro t ht
    rw [avg_diff_eq]
    have hdA : detAverage 0 γ (matApply G) η t = detAverage 0 γ' (matApply G) η t := by
      unfold detAverage
      rw [Finset.sum_congr rfl (fun i _ => (detIterate_congr_gamma 0 γ γ' hγ'succ _ η i))]
    rw [hdA, hrep t ht, matApply_zero, smul_zero, zero_sub]
    have hsq : 0 ≤ (Real.sqrt t)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hsumb : ∑ j ∈ Finset.Ico 1 t, ‖η j‖ ≤ ∑ i ∈ Finset.range t, b i := by
      have h1 : ∑ j ∈ Finset.Ico 1 t, ‖η j‖ = ∑ i ∈ Finset.range (t - 1), b i := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hηb (1 + i) (by omega)]; congr 1; omega
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun i _ _ => hb0 i)
    have hA : ‖∑ j ∈ Finset.Ico 1 t, matApply G⁻¹ (η j)‖ ≤ matNorm G⁻¹ * ∑ j ∈ Finset.Ico 1 t, ‖η j‖ := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => matApply_norm_le _ _)
    have hW : ‖∑ j ∈ Finset.Ico 1 t, matApply (lemW G γ' j t) (η j)‖ ≤ |K| * ∑ j ∈ Finset.Ico 1 t, ‖η j‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      exact (matApply_norm_le _ _).trans
        (mul_le_mul_of_nonneg_right ((hKw j t hj.1 hj.2).trans (le_abs_self K)) (norm_nonneg _))
    calc _
        ≤ ‖(Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply G⁻¹ (η j)‖ +
          ‖(Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply (lemW G γ' j t) (η j)‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_neg]
      _ ≤ (Real.sqrt t)⁻¹ * (matNorm G⁻¹ * ∑ j ∈ Finset.Ico 1 t, ‖η j‖) +
          (Real.sqrt t)⁻¹ * (|K| * ∑ j ∈ Finset.Ico 1 t, ‖η j‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hsq]
          exact add_le_add (mul_le_mul_of_nonneg_left hA hsq) (mul_le_mul_of_nonneg_left hW hsq)
      _ = C * ((Real.sqrt t)⁻¹ * ∑ j ∈ Finset.Ico 1 t, ‖η j‖) := by rw [hCdef]; ring
      _ ≤ C * ((Real.sqrt t)⁻¹ * ∑ i ∈ Finset.range t, b i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumb hsq) hC0
  set a : ℕ → ℝ := fun i => ‖x i - xstar‖ ^ (1 + lam) with hadef
  have ha0 : ∀ i, 0 ≤ a i := fun i => Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i ≥ i₀, ‖x i - xstar‖ ≤ ε := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hconv).eventually (ge_mem_nhds hε)
    exact eventually_atTop.1 this
  set B : ℝ := ∑ i ∈ Finset.range i₀, b i with hBdef
  have hbsum : ∀ t, ∑ i ∈ Finset.range t, b i ≤ |K₁| * ∑ i ∈ Finset.range t, a i + B := by
    intro t
    have hpt : ∀ i, b i ≤ |K₁| * a i + (if i < i₀ then b i else 0) := by
      intro i
      by_cases hi : i < i₀
      · rw [if_pos hi]; nlinarith [abs_nonneg K₁, ha0 i]
      · rw [if_neg hi, add_zero]
        exact (hK₁ (x i) (hi₀ i (by omega))).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K₁) (ha0 i))
    calc ∑ i ∈ Finset.range t, b i
        ≤ ∑ i ∈ Finset.range t, (|K₁| * a i + (if i < i₀ then b i else 0)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = |K₁| * ∑ i ∈ Finset.range t, a i + ∑ i ∈ Finset.range t, (if i < i₀ then b i else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hb0 i)
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact hi.2
  have hka := kron_sqrt a ha0 hsum
  have hB : Tendsto (fun t : ℕ => (Real.sqrt t)⁻¹ * B) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℕ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using this.mul_const B
  have hlim : Tendsto (fun t : ℕ => C * (|K₁| * ((Real.sqrt t)⁻¹ * ∑ i ∈ Finset.range t, a i)
      + (Real.sqrt t)⁻¹ * B)) atTop (𝓝 0) := by
    simpa using ((hka.const_mul |K₁|).add hB).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with t ht
  refine (hbound t ht).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have hsq : 0 ≤ (Real.sqrt t)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc (Real.sqrt t)⁻¹ * ∑ i ∈ Finset.range t, b i
      ≤ (Real.sqrt t)⁻¹ * (|K₁| * ∑ i ∈ Finset.range t, a i + B) :=
        mul_le_mul_of_nonneg_left (hbsum t) hsq
    _ = _ := by ring
