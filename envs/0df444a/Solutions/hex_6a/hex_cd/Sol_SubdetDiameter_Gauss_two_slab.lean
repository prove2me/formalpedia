-- Prove2me | solution 1 for SubdetDiameter.Gauss.two_slab
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:40.182489+00:00
-- url     : https://prove2.me/submissions/fe761022-d896-42c5-bf9b-156cb851cad9

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_two_slab
lemma gauss_Icc (t : ℝ) (_ht : 0 ≤ t) :
    gaussianReal 0 1 (Set.Icc (-t) t) ≤ ENNReal.ofReal (2 * t) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Set.Icc (-t) t, gaussianPDF 0 1 x ≤ ∫⁻ _ in Set.Icc (-t) t, 1 := by
        apply lintegral_mono
        intro x
        rw [gaussianPDF, gaussianPDFReal]
        apply ENNReal.ofReal_le_one.mpr
        have h1 : (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
          apply inv_le_one_of_one_le₀
          rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
          nlinarith [Real.pi_gt_three]
        have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have : 0 ≤ (x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
          linarith [neg_div (2 * ((1 : NNReal) : ℝ)) ((x - 0) ^ 2)]
        calc (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
              Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 * 1 := by
              apply mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
    _ = ENNReal.ofReal (2 * t) := by
        rw [setLIntegral_const, one_mul, Real.volume_Icc]
        congr 1; ring
lemma prob_two (n : ℕ) (e₁ e₂ : EuclideanSpace ℝ (Fin n)) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | |⟪x, e₁⟫| ≤ s ∧ |⟪x, e₂⟫| ≤ t} ≤
      ENNReal.ofReal (2 * s) * ENNReal.ofReal (2 * t) := by
  classical
  have hne : e₁ ≠ e₂ := by
    intro h; rw [h, real_inner_self_eq_norm_sq, h₂] at h₁₂; norm_num at h₁₂
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  set V : Set (EuclideanSpace ℝ (Fin n)) := {e₁, e₂} with hVdef
  have hV : Orthonormal ℝ ((↑) : V → EuclideanSpace ℝ (Fin n)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [hVdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [h₁, h₂, h₁₂, h₂₁, hne, hne.symm]
  obtain ⟨u, b, hVu, hb⟩ := hV.exists_orthonormalBasis_extension
  have hm1 : e₁ ∈ u := hVu (by simp [hVdef])
  have hm2 : e₂ ∈ u := hVu (by simp [hVdef])
  let i₁ : u := ⟨e₁, hm1⟩
  let i₂ : u := ⟨e₂, hm2⟩
  have hi : i₁ ≠ i₂ := by
    intro h; apply hne; exact congrArg Subtype.val h
  have hbi₁ : b i₁ = e₁ := by rw [hb]
  have hbi₂ : b i₂ = e₂ := by rw [hb]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  have hmeas : Measurable (fun x : u → ℝ => ∑ i, x i • b i) := by fun_prop
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | |⟪x, e₁⟫| ≤ s ∧ |⟪x, e₂⟫| ≤ t} := by
    apply IsClosed.measurableSet
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => |⟪x, e₁⟫|) :=
      continuous_abs.comp (continuous_id.inner continuous_const)
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => |⟪x, e₂⟫|) :=
      continuous_abs.comp (continuous_id.inner continuous_const)
    exact (isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)
  rw [Measure.map_apply hmeas hset]
  have hcoord : ∀ (x : u → ℝ) (j : u), ⟪∑ i, x i • b i, b j⟫ = x j := by
    intro x j
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    have := b.orthonormal
    rw [orthonormal_iff_ite] at this
    simp_rw [this]
    simp
  let S : u → Set ℝ := fun i => if i = i₁ then Set.Icc (-s) s else if i = i₂ then Set.Icc (-t) t
    else Set.univ
  have hsub : (fun x : u → ℝ => ∑ i, x i • b i) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | |⟪x, e₁⟫| ≤ s ∧ |⟪x, e₂⟫| ≤ t} ⊆ Set.univ.pi S := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
    rw [← hbi₁, ← hbi₂, hcoord, hcoord] at hx
    intro i _
    simp only [S]
    split_ifs with h1 h2
    · subst h1; exact abs_le.mp hx.1
    · subst h2; exact abs_le.mp hx.2
    · trivial
  refine (measure_mono hsub).trans ?_
  rw [Measure.pi_pi]
  have hle1 : ∀ i, gaussianReal 0 1 (S i) ≤ 1 := fun i => prob_le_one
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
  have hi₂mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hi₂mem]
  have hrest : ∏ x ∈ (Finset.univ.erase i₁).erase i₂, gaussianReal 0 1 (S x) ≤ 1 :=
    Finset.prod_le_one' (fun i _ => hle1 i)
  have hS1 : S i₁ = Set.Icc (-s) s := by simp [S]
  have hS2 : S i₂ = Set.Icc (-t) t := by simp [S, hi.symm]
  rw [hS1, hS2]
  calc gaussianReal 0 1 (Set.Icc (-s) s) * (gaussianReal 0 1 (Set.Icc (-t) t) *
        ∏ x ∈ (Finset.univ.erase i₁).erase i₂, gaussianReal 0 1 (S x))
      ≤ ENNReal.ofReal (2 * s) * (ENNReal.ofReal (2 * t) * 1) := by
        gcongr
        · exact gauss_Icc s hs
        · exact gauss_Icc t ht
    _ = _ := by rw [mul_one]
end SubdetDiameter.Gauss.Aux_two_slab
open SubdetDiameter.Gauss.Aux_two_slab in
theorem solution (n : ℕ) (h₁ h₂ : EuclideanSpace ℝ (Fin n))
    (hli : LinearIndependent ℝ ![h₁, h₂]) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 ≤ δ →
      stdGaussian (EuclideanSpace ℝ (Fin n)) {x | |⟪x, h₁⟫| ≤ δ ∧ |⟪x, h₂⟫| ≤ δ} ≤
        ENNReal.ofReal (K * δ ^ 2) := by
  rw [LinearIndependent.pair_iff] at hli
  have hh1 : h₁ ≠ 0 := by
    intro h; have := hli 1 0 (by simp [h]); norm_num at this
  have hn1 : 0 < ‖h₁‖ := norm_pos_iff.mpr hh1
  set e₁ : EuclideanSpace ℝ (Fin n) := ‖h₁‖⁻¹ • h₁ with he₁
  have he₁n : ‖e₁‖ = 1 := by
    rw [he₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn1.ne']
  set c : ℝ := ⟪h₂, e₁⟫ with hc
  set w : EuclideanSpace ℝ (Fin n) := h₂ - c • e₁ with hw
  have hw0 : w ≠ 0 := by
    intro h
    have : (-(c * ‖h₁‖⁻¹)) • h₁ + (1 : ℝ) • h₂ = 0 := by
      rw [hw, sub_eq_zero] at h
      rw [h, he₁, one_smul, smul_smul, neg_smul, neg_add_cancel]
    have := (hli _ _ this).2; norm_num at this
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set e₂ : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w with he₂
  have he₂n : ‖e₂‖ = 1 := by
    rw [he₂, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  have he₁e₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁n]; norm_num
  have hortho : ⟪e₁, e₂⟫ = 0 := by
    rw [he₂, real_inner_smul_right, hw, inner_sub_right, real_inner_smul_right, he₁e₁, hc,
      real_inner_comm]
    ring
  have hh2 : h₂ = c • e₁ + ‖w‖ • e₂ := by
    rw [he₂, smul_smul (‖w‖) (‖w‖⁻¹) w, mul_inv_cancel₀ hwn.ne', one_smul, hw]; abel
  set a : ℝ := ‖h₁‖⁻¹
  set B : ℝ := (1 + |c| * a) / ‖w‖
  have ha : 0 ≤ a := inv_nonneg.mpr (norm_nonneg _)
  have hB : 0 ≤ B := by positivity
  refine ⟨4 * a * B, fun δ hδ => ?_⟩
  have hsub : {x : EuclideanSpace ℝ (Fin n) | |⟪x, h₁⟫| ≤ δ ∧ |⟪x, h₂⟫| ≤ δ} ⊆
      {x | |⟪x, e₁⟫| ≤ a * δ ∧ |⟪x, e₂⟫| ≤ B * δ} := by
    rintro x ⟨hx1, hx2⟩
    have k1 : ⟪x, e₁⟫ = a * ⟪x, h₁⟫ := by rw [he₁, real_inner_smul_right]
    have k1' : |⟪x, e₁⟫| ≤ a * δ := by
      rw [k1, abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hx1 ha
    refine ⟨k1', ?_⟩
    have k2 : ⟪x, h₂⟫ = c * ⟪x, e₁⟫ + ‖w‖ * ⟪x, e₂⟫ := by
      rw [hh2]; simp only [inner_add_right, real_inner_smul_right]
    have k3 : ⟪x, e₂⟫ = (⟪x, h₂⟫ - c * ⟪x, e₁⟫) / ‖w‖ := by
      rw [k2]; field_simp; ring
    rw [k3, abs_div, abs_of_pos hwn]
    show |⟪x, h₂⟫ - c * ⟪x, e₁⟫| / ‖w‖ ≤ (1 + |c| * a) / ‖w‖ * δ
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hwn.le
    calc |⟪x, h₂⟫ - c * ⟪x, e₁⟫| ≤ |⟪x, h₂⟫| + |c| * |⟪x, e₁⟫| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ δ + |c| * (a * δ) := by gcongr
      _ = (1 + |c| * a) * δ := by ring
  refine (measure_mono hsub).trans ?_
  refine (prob_two n e₁ e₂ he₁n he₂n hortho (a * δ) (B * δ) (by positivity)
    (by positivity)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring
