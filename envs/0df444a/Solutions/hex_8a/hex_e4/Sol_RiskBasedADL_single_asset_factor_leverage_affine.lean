-- Prove2me | solution 1 for RiskBasedADL.single_asset_factor_leverage_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:18:32.004758+00:00
-- url     : https://prove2.me/submissions/c5cc4496-ddbf-4acf-b4c5-aa5dd4246c30

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RBADL_FACTOR
open RiskBasedADL

variable {n d : ℕ}

lemma lo_le_zero (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) : M.lo i k ≤ 0 := by
  unfold MultiAssetModel.lo; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma zero_le_up (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) : 0 ≤ M.up i k := by
  unfold MultiAssetModel.up; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma lo_eq_zero (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) (h : M.Q k = 0) :
    M.lo i k = 0 := by simp [MultiAssetModel.lo, h]

lemma up_eq_zero (M : MultiAssetModel n d) (i : Fin n) (k : Fin d) (h : M.Q k = 0) :
    M.up i k = 0 := by simp [MultiAssetModel.up, h]

/-- the off-`k₀` part of the factor exposure -/
noncomputable def S (M : MultiAssetModel n d) (v : Fin d → ℝ) (k₀ : Fin d) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k

lemma factorLev_eq (M : MultiAssetModel n d) (v : Fin d → ℝ) (k₀ : Fin d) (i : Fin n)
    (xi : Fin d → ℝ) (h : ∀ k, k ≠ k₀ → xi k = 0) :
    M.factorLev v i xi = 1 / M.E i * S M v k₀ i + v k₀ / M.E i * (M.q i k₀ - xi k₀) := by
  unfold MultiAssetModel.factorLev S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have : ∑ k ∈ Finset.univ.erase k₀, v k * (M.q i k - xi k) =
      ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [h k (Finset.ne_of_mem_erase hk), sub_zero]
  rw [this]; ring

lemma single_off (k₀ : Fin d) (t : ℝ) : ∀ k, k ≠ k₀ → (Pi.single k₀ t : Fin d → ℝ) k = 0 := by
  intro k hk; simp [hk]

lemma mem_Y_off (M : MultiAssetModel n d) (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0)
    (i : Fin n) (xi : Fin d → ℝ) (hxi : xi ∈ M.Y i) : ∀ k, k ≠ k₀ → xi k = 0 := by
  intro k hk
  have h := hxi k
  rw [lo_eq_zero M i k (hQ k hk), up_eq_zero M i k (hQ k hk)] at h
  exact le_antisymm h.2 h.1

lemma single_mem_Y (M : MultiAssetModel n d) (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0)
    (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc (M.lo i k₀) (M.up i k₀)) :
    (Pi.single k₀ t : Fin d → ℝ) ∈ M.Y i := by
  intro k
  by_cases hk : k = k₀
  · subst hk; simpa using ht
  · rw [single_off k₀ t k hk, lo_eq_zero M i k (hQ k hk), up_eq_zero M i k (hQ k hk)]
    exact ⟨le_rfl, le_rfl⟩

lemma affine_image (α β lo up : ℝ) (hβ : β ≠ 0) (hlu : lo ≤ up) :
    (fun t => α + β * t) '' Set.Icc lo up =
      Set.Icc (min (α + β * lo) (α + β * up)) (max (α + β * lo) (α + β * up)) := by
  ext ℓ; constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    rcases lt_or_gt_of_ne hβ with h | h
    · have e1 : α + β * up ≤ α + β * t := by nlinarith
      have e2 : α + β * t ≤ α + β * lo := by nlinarith
      exact ⟨le_trans (min_le_right _ _) e1, le_trans e2 (le_max_left _ _)⟩
    · have e1 : α + β * lo ≤ α + β * t := by nlinarith
      have e2 : α + β * t ≤ α + β * up := by nlinarith
      exact ⟨le_trans (min_le_left _ _) e1, le_trans e2 (le_max_right _ _)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(ℓ - α) / β, ?_, by simp only; field_simp; ring⟩
    rcases lt_or_gt_of_ne hβ with h | h
    · have hle : α + β * up ≤ α + β * lo := by nlinarith
      rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
      constructor
      · rw [le_div_iff_of_neg h]; linarith
      · rw [div_le_iff_of_neg h]; linarith
    · have hle : α + β * lo ≤ α + β * up := by nlinarith
      rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
      constructor
      · rw [le_div_iff₀ h]; linarith
      · rw [div_le_iff₀ h]; linarith

section single
variable (M : MultiAssetModel n d) (v : Fin d → ℝ) (k₀ : Fin d) (i : Fin n)

noncomputable def α : ℝ := 1 / M.E i * S M v k₀ i + v k₀ / M.E i * M.q i k₀
noncomputable def β : ℝ := -(v k₀ / M.E i)

lemma lo_le_up : M.lo i k₀ ≤ M.up i k₀ := le_trans (lo_le_zero M i k₀) (zero_le_up M i k₀)

lemma factorLev_affine (xi : Fin d → ℝ) (h : ∀ k, k ≠ k₀ → xi k = 0) :
    M.factorLev v i xi = α M v k₀ i + β M v k₀ i * xi k₀ := by
  rw [factorLev_eq M v k₀ i xi h]; unfold α β; ring

lemma image_eq (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) :
    M.factorLev v i '' M.Y i = (fun t => α M v k₀ i + β M v k₀ i * t) '' Set.Icc (M.lo i k₀) (M.up i k₀) := by
  ext ℓ; constructor
  · rintro ⟨xi, hxi, rfl⟩
    refine ⟨xi k₀, hxi k₀, ?_⟩
    simp only
    rw [factorLev_affine M v k₀ i xi (mem_Y_off M k₀ hQ i xi hxi)]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Pi.single k₀ t, single_mem_Y M k₀ hQ i t ht, ?_⟩
    rw [factorLev_affine M v k₀ i _ (single_off k₀ t)]
    simp

lemma beta_ne (h32 : M.Assumption32) (hv : v k₀ ≠ 0) : β M v k₀ i ≠ 0 := by
  unfold β; have := h32 i; exact neg_ne_zero.2 (div_ne_zero hv this.ne')

lemma image_Icc (h32 : M.Assumption32) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) :
    M.factorLev v i '' M.Y i = Set.Icc (M.levLo v i) (M.levHi v i) ∧
      M.levLo v i ≤ M.levHi v i := by
  have hA := affine_image (α M v k₀ i) (β M v k₀ i) _ _ (beta_ne M v k₀ i h32 hv) (lo_le_up M k₀ i)
  rw [← image_eq M v k₀ i hQ] at hA
  have hmm : min (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) ≤
      max (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) :=
    min_le_max
  have hlo : M.levLo v i = min (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) := by
    unfold MultiAssetModel.levLo; rw [hA, csInf_Icc hmm]
  have hhi : M.levHi v i = max (α M v k₀ i + β M v k₀ i * M.lo i k₀) (α M v k₀ i + β M v k₀ i * M.up i k₀) := by
    unfold MultiAssetModel.levHi; rw [hA, csSup_Icc hmm]
  rw [hA, hlo, hhi]; exact ⟨rfl, hmm⟩

/-- the explicit inverse `x^{k₀}_i(ℓ)` -/
noncomputable def g (ℓ : ℝ) : ℝ := M.q i k₀ - (M.E i * ℓ - S M v k₀ i) / v k₀

lemma g_spec (h32 : M.Assumption32) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0)
    (ℓ : ℝ) (hℓ : ℓ ∈ Set.Icc (M.levLo v i) (M.levHi v i)) :
    g M v k₀ i ℓ ∈ Set.Icc (M.lo i k₀) (M.up i k₀) ∧
      M.factorLev v i (Pi.single k₀ (g M v k₀ i ℓ)) = ℓ := by
  have hE : M.E i ≠ 0 := (h32 i).ne'
  have hg : g M v k₀ i ℓ = (ℓ - α M v k₀ i) / β M v k₀ i := by
    unfold g α β; field_simp; ring
  have hβ := beta_ne M v k₀ i h32 hv
  rw [← (image_Icc M v k₀ i h32 hQ hv).1, image_eq M v k₀ i hQ] at hℓ
  obtain ⟨t, ht, hteq⟩ := hℓ
  simp only at hteq
  have htg : t = g M v k₀ i ℓ := by
    rw [hg, ← hteq]; field_simp; ring
  rw [← htg]
  refine ⟨ht, ?_⟩
  rw [factorLev_affine M v k₀ i _ (single_off k₀ t)]
  simpa using hteq

end single

/-! ### `ψ` -/

section psi
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ϵ : Ω → ℝ)

lemma integrable_part (hm : Measurable ϵ) (hi : Integrable ϵ P) (z : ℝ) :
    Integrable (fun ω => max (ϵ ω * z - 1) 0) P := by
  refine Integrable.mono' ((hi.norm.mul_const |z|).add (integrable_const (1 : ℝ))) ?_ ?_
  · exact ((hm.mul_const z).sub_const 1).max measurable_const |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    show max _ _ ≤ |ϵ ω| * |z| + 1
    apply max_le
    · have : ϵ ω * z ≤ |ϵ ω| * |z| := by rw [← abs_mul]; exact le_abs_self _
      linarith
    · positivity

lemma psi_dist (hm : Measurable ϵ) (hi : Integrable ϵ P) (z z' : ℝ) :
    |psi P ϵ z - psi P ϵ z'| ≤ (∫ ω, |ϵ ω| ∂P) * |z - z'| := by
  unfold psi
  rw [← integral_sub (integrable_part P ϵ hm hi z) (integrable_part P ϵ hm hi z'),
    ← integral_mul_const]
  refine le_trans (abs_integral_le_integral_abs) (integral_mono_of_nonneg ?_ (hi.abs.mul_const _) ?_)
  · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    simp only
    refine le_trans (abs_max_sub_max_le_abs _ _ _) (le_of_eq ?_)
    rw [show ϵ ω * z - 1 - (ϵ ω * z' - 1) = ϵ ω * (z - z') by ring, abs_mul]

lemma psi_continuous (hm : Measurable ϵ) (hi : Integrable ϵ P) : Continuous (psi P ϵ) := by
  have hK : 0 ≤ ∫ ω, |ϵ ω| ∂P := integral_nonneg (fun _ => abs_nonneg _)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_, hK⟩) (fun z z' => ?_)).continuous
  simp only [Real.dist_eq]
  exact psi_dist P ϵ hm hi z z'

end psi

section target
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ϵ : Ω → ℝ)
  (M : MultiAssetModel n d) (v : Fin d → ℝ)

lemma ellStar_mem (hm : Measurable ϵ) (hi : Integrable ϵ P) (i : Fin n) (η : ℝ)
    (hle : M.levLo v i ≤ M.levHi v i) :
    M.ellStar P ϵ v i η ∈ M.targetSet P ϵ v i η := by
  have hc : Continuous (fun z => psi P ϵ z - η * z) :=
    (psi_continuous P ϵ hm hi).sub (continuous_const.mul continuous_id)
  obtain ⟨z0, hz0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hle) hc.continuousOn
  have hne : (M.targetSet P ϵ v i η).Nonempty := ⟨z0, hz0, fun w hw => hmin hw⟩
  have hcl : IsClosed (M.targetSet P ϵ v i η) := by
    have : M.targetSet P ϵ v i η = Set.Icc (M.levLo v i) (M.levHi v i) ∩
        ⋂ w ∈ Set.Icc (M.levLo v i) (M.levHi v i), {z | psi P ϵ z - η * z ≤ psi P ϵ w - η * w} := by
      ext z; simp [MultiAssetModel.targetSet]
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun w _ => isClosed_le hc continuous_const)
  exact hcl.csInf_mem hne ⟨M.levLo v i, fun z hz => hz.1.1⟩

end target

/-! ### objective -/

section objective
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (M : MultiAssetModel n d) (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)

lemma shortfall_eq (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT) (i : Fin n)
    (xi : Fin d → ℝ) (ω : Ω) :
    M.shortfall i xi (pT ω) = M.E i * max (ϵ ω * M.factorLev v i xi - 1) 0 := by
  have hE : 0 < M.E i := h32 i
  have key : M.equity i xi (pT ω) = M.E i - ϵ ω * ∑ k, v k * (M.q i k - xi k) := by
    rw [h36.2.2.2 ω]
    simp only [MultiAssetModel.equity, MultiAssetModel.E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ k, M.q i k * (M.pe i k - (M.pτ k + ϵ ω * v k)) -
        ∑ k, xi k * (M.pτ k - (M.pτ k + ϵ ω * v k)) =
        ∑ k, M.q i k * (M.pe i k - M.pτ k) - ∑ k, ϵ ω * (v k * (M.q i k - xi k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [Finset.mul_sum]; linarith
  unfold MultiAssetModel.shortfall
  rw [key, mul_max_of_nonneg _ _ hE.le, mul_zero]
  congr 1
  unfold MultiAssetModel.factorLev
  field_simp
  ring

lemma objective_eq (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (y : Fin n → Fin d → ℝ) :
    M.objective P pT y = ∑ i, M.E i * psi P ϵ (M.factorLev v i (y i)) := by
  unfold MultiAssetModel.objective MultiAssetModel.loss
  simp_rw [shortfall_eq P M pT v ϵ h32 h36]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_part P ϵ h36.1 h36.2.1 _).const_mul _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul]; rfl

lemma sum_E_lev (h32 : M.Assumption32) (y : Fin n → Fin d → ℝ) (hy : ∑ i, y i = M.Q) :
    ∑ i, M.E i * M.factorLev v i (y i) = ∑ k, v k * (∑ i, M.q i k - M.Q k) := by
  have h1 : ∀ i, M.E i * M.factorLev v i (y i) = ∑ k, v k * (M.q i k - y i k) := by
    intro i; unfold MultiAssetModel.factorLev; field_simp [(h32 i).ne']
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  rw [← hy, Finset.sum_apply]

/-- Lagrangian verification: any feasible allocation realizing the targets `ℓ⋆(η)` of a
budget solution `η` is optimal. -/
lemma optimal_of_targets (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT) (η : ℝ)
    (hη : M.BudgetEq P ϵ v η) (xs : Fin n → Fin d → ℝ) (hxs : xs ∈ M.feasible)
    (hlev : ∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η)
    (hmem : ∀ i, M.ellStar P ϵ v i η ∈ M.targetSet P ϵ v i η)
    (hrange : ∀ i, ∀ yi ∈ M.Y i, M.factorLev v i yi ∈ Set.Icc (M.levLo v i) (M.levHi v i)) :
    M.IsOptimal P pT xs := by
  refine ⟨hxs, fun y hy => ?_⟩
  rw [objective_eq P M pT v ϵ h32 h36, objective_eq P M pT v ϵ h32 h36]
  have hloc : ∀ i, M.E i * (psi P ϵ (M.ellStar P ϵ v i η) - η * M.ellStar P ϵ v i η) ≤
      M.E i * (psi P ϵ (M.factorLev v i (y i)) - η * M.factorLev v i (y i)) := fun i =>
    mul_le_mul_of_nonneg_left ((hmem i).2 _ (hrange i (y i) (hy.2 i))) (h32 i).le
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hloc i)
  simp only [mul_sub, Finset.sum_sub_distrib] at hs
  have hb1 : ∑ i, M.E i * (η * M.ellStar P ϵ v i η) = η * ∑ k, v k * (∑ i, M.q i k - M.Q k) := by
    rw [← hη, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hb2 : ∑ i, M.E i * (η * M.factorLev v i (y i)) = η * ∑ k, v k * (∑ i, M.q i k - M.Q k) := by
    rw [← sum_E_lev M v h32 y hy.1, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [hlev]
  linarith

end objective

/-! ### the explicit single-asset allocation (Corollary B.10) -/

section explicit
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (M : MultiAssetModel n d) (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)

lemma explicit_main (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) (η : ℝ)
    (hη : M.BudgetEq P ϵ v η) :
    (fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀)) ∈ M.feasible ∧
      M.IsOptimal P pT (fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀)) := by
  set xs : Fin n → Fin d → ℝ := fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀) with hxs_def
  have hrng : ∀ i, M.factorLev v i '' M.Y i = Set.Icc (M.levLo v i) (M.levHi v i) ∧
      M.levLo v i ≤ M.levHi v i := fun i => image_Icc M v k₀ i h32 hQ hv
  have hmem : ∀ i, M.ellStar P ϵ v i η ∈ M.targetSet P ϵ v i η := fun i =>
    ellStar_mem P ϵ M v h36.1 h36.2.1 i η (hrng i).2
  have hspec : ∀ i, g M v k₀ i (M.ellStar P ϵ v i η) ∈ Set.Icc (M.lo i k₀) (M.up i k₀) ∧
      M.factorLev v i (Pi.single k₀ (g M v k₀ i (M.ellStar P ϵ v i η))) = M.ellStar P ϵ v i η :=
    fun i => g_spec M v k₀ i h32 hQ hv _ (hmem i).1
  have hxs_i : ∀ i, xs i = Pi.single k₀ (g M v k₀ i (M.ellStar P ϵ v i η)) := fun i => rfl
  have hY : ∀ i, xs i ∈ M.Y i := fun i => by
    rw [hxs_i]; exact single_mem_Y M k₀ hQ i _ (hspec i).1
  have hlev : ∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η := fun i => by
    rw [hxs_i]; exact (hspec i).2
  -- clearing
  have hsum : ∑ i, xs i = M.Q := by
    funext k
    rw [Finset.sum_apply]
    by_cases hk : k = k₀
    · rw [hk]
      have hx : ∀ i, xs i k₀ = M.q i k₀ - (M.E i * M.ellStar P ϵ v i η - S M v k₀ i) / v k₀ := by
        intro i; simp [hxs_def, S]
      simp_rw [hx]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
      have hη' : ∑ i, M.E i * M.ellStar P ϵ v i η = ∑ k, v k * (∑ i, M.q i k - M.Q k) := hη
      have e1 : ∑ k, v k * (∑ i, M.q i k - M.Q k) =
          ∑ i, ∑ k, v k * M.q i k - ∑ k, v k * M.Q k := by
        rw [← Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_sub, Finset.mul_sum]
      have e2 : ∑ k, v k * M.Q k = v k₀ * M.Q k₀ :=
        Finset.sum_eq_single k₀ (fun k _ hk => by rw [hQ k hk, mul_zero]) (by simp)
      have e3 : ∑ i, ∑ k, v k * M.q i k = v k₀ * ∑ i, M.q i k₀ + ∑ i, S M v k₀ i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
      rw [hη', e1, e2, e3]
      field_simp
      ring
    · rw [hQ k hk]
      exact Finset.sum_eq_zero (fun i _ => single_off k₀ _ k hk)
  have hfeas : xs ∈ M.feasible := ⟨hsum, hY⟩
  refine ⟨hfeas, optimal_of_targets P M pT v ϵ h32 h36 η hη xs hfeas hlev hmem ?_⟩
  intro i yi hyi
  rw [← (hrng i).1]; exact ⟨yi, hyi, rfl⟩

end explicit

end RBADL_FACTOR

open RiskBasedADL RBADL_FACTOR

theorem solution {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) (i : Fin n) :
    (∀ xi ∈ M.Y i, ∀ k, k ≠ k₀ → xi k = 0) ∧
    (∀ xi ∈ M.Y i, M.factorLev v i xi =
      1 / M.E i * (∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) +
        v k₀ / M.E i * (M.q i k₀ - xi k₀)) ∧
    Set.BijOn (fun t : ℝ => M.factorLev v i (Pi.single k₀ t)) (Set.Icc (M.lo i k₀) (M.up i k₀))
      (Set.Icc (M.levLo v i) (M.levHi v i)) ∧
    ∀ ℓ ∈ Set.Icc (M.levLo v i) (M.levHi v i),
      M.q i k₀ - (M.E i * ℓ - ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀ ∈
          Set.Icc (M.lo i k₀) (M.up i k₀) ∧
        M.factorLev v i
          (Pi.single k₀ (M.q i k₀ - (M.E i * ℓ - ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀))
          = ℓ := by
  have hrng := image_Icc M v k₀ i h32 hQ hv
  refine ⟨fun xi hxi => mem_Y_off M k₀ hQ i xi hxi,
    fun xi hxi => factorLev_eq M v k₀ i xi (mem_Y_off M k₀ hQ i xi hxi), ⟨?_, ?_, ?_⟩,
    fun ℓ hℓ => g_spec M v k₀ i h32 hQ hv ℓ hℓ⟩
  · intro t ht
    rw [← hrng.1]
    exact ⟨_, single_mem_Y M k₀ hQ i t ht, rfl⟩
  · intro t₁ _ t₂ _ h
    simp only at h
    rw [factorLev_affine M v k₀ i _ (single_off k₀ t₁),
      factorLev_affine M v k₀ i _ (single_off k₀ t₂)] at h
    simp only [Pi.single_eq_same] at h
    have hβ := beta_ne M v k₀ i h32 hv
    have : β M v k₀ i * (t₁ - t₂) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hβ
    · linarith
  · intro ℓ hℓ
    exact ⟨_, (g_spec M v k₀ i h32 hQ hv ℓ hℓ).1, (g_spec M v k₀ i h32 hQ hv ℓ hℓ).2⟩
