-- Prove2me | solution 1 for KallMayerSLP.RecourseBounds.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:54:28.975834+00:00
-- url     : https://prove2.me/submissions/7442d732-4636-427c-8340-3de4aa336458

import Mathlib
import Definitions.hex_4d.hex_f6.Def_NumStochOpt_Bounds_EdmundsonMadansky

open MeasureTheory

namespace KMSepAux

lemma convex_bounds {φ : ℝ → ℝ} {a b : ℝ} (hφ : ConvexOn ℝ (Set.Icc a b) φ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    2 * φ ((a + b) / 2) - max (φ a) (φ b) ≤ φ t ∧ φ t ≤ max (φ a) (φ b) := by
  have hmax : ∀ u ∈ Set.Icc a b, φ u ≤ max (φ a) (φ b) := fun u hu =>
    hφ.le_max_of_mem_Icc (Set.left_mem_Icc.2 (hu.1.trans hu.2))
      (Set.right_mem_Icc.2 (hu.1.trans hu.2)) hu
  refine ⟨?_, hmax t ht⟩
  have ht' : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := hφ.2 ht ht' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e : (1/2 : ℝ) • t + (1/2 : ℝ) • (a + b - t) = (a + b) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  linarith [hmax _ ht']

lemma measurable_eqOn {φ : ℝ → ℝ} {a b : ℝ} (hφ : ConvexOn ℝ (Set.Icc a b) φ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Set.EqOn φ g (Set.Icc a b) := by
  have hc : ContinuousOn φ (Set.Ioo a b) :=
    (hφ.subset Set.Ioo_subset_Icc_self (convex_Ioo a b)).continuousOn isOpen_Ioo
  have hm : Measurable ((Set.Ioo a b).piecewise φ 0) :=
    hc.measurable_piecewise continuousOn_const measurableSet_Ioo
  classical
  refine ⟨fun t => if t = a then φ a else if t = b then φ b else (Set.Ioo a b).piecewise φ 0 t,
    ?_, ?_⟩
  · exact Measurable.ite (measurableSet_singleton a) measurable_const
      (Measurable.ite (measurableSet_singleton b) measurable_const hm)
  · intro t ht
    simp only
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · have : t ∈ Set.Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
      simp [Set.piecewise, this]

lemma integrable_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → ℝ) (hξ : AEMeasurable ξ P) (a b : ℝ) (hsupp : ∀ᵐ ω ∂P, ξ ω ∈ Set.Icc a b)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Icc a b) φ) : Integrable (fun ω => φ (ξ ω)) P := by
  obtain ⟨g, hg, heq⟩ := measurable_eqOn hφ
  have hae : (fun ω => g (ξ ω)) =ᵐ[P] fun ω => φ (ξ ω) := by
    filter_upwards [hsupp] with ω hω using (heq hω).symm
  refine Integrable.congr ?_ hae
  refine Integrable.of_bound (C := |max (φ a) (φ b)| + |2 * φ ((a + b) / 2) - max (φ a) (φ b)|)
    (hg.comp_aemeasurable hξ).aestronglyMeasurable ?_
  filter_upwards [hsupp] with ω hω
  rw [← heq hω, Real.norm_eq_abs]
  obtain ⟨h1, h2⟩ := convex_bounds hφ hω
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (2 * φ ((a + b) / 2) - max (φ a) (φ b)), abs_nonneg (max (φ a) (φ b))]
  · linarith [le_abs_self (max (φ a) (φ b)),
      abs_nonneg (2 * φ ((a + b) / 2) - max (φ a) (φ b))]

lemma chord {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hφ : ConvexOn ℝ (Set.Icc a b) φ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    φ t ≤ (b - t) / (b - a) * φ a + (t - a) / (b - a) * φ b := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h := hφ.2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le)
    (div_nonneg (sub_nonneg.2 ht.2) hba.le) (div_nonneg (sub_nonneg.2 ht.1) hba.le)
    (by rw [← add_div, div_eq_one_iff_eq hba.ne']; ring)
  have e : ((b - t) / (b - a)) • a + ((t - a) / (b - a)) • b = t := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simpa [smul_eq_mul] using h

lemma em_one_dim {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ) (hξ : AEMeasurable ξ P)
    (a b : ℝ) (hab : a < b) (hsupp : ∀ᵐ ω ∂P, ξ ω ∈ Set.Icc a b)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Icc a b) φ) :
    ∫ ω, φ (ξ ω) ∂P ≤
      NumStochOpt.Bounds.emProb a b (∫ ω, ξ ω ∂P) false * φ a +
        NumStochOpt.Bounds.emProb a b (∫ ω, ξ ω ∂P) true * φ b := by
  have hξi : Integrable ξ P := by
    have := integrable_comp P ξ hξ a b hsupp id (convexOn_id (convex_Icc a b))
    simpa using this
  have hφi := integrable_comp P ξ hξ a b hsupp φ hφ
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hR : Integrable (fun ω => (b - ξ ω) / (b - a) * φ a + (ξ ω - a) / (b - a) * φ b) P := by
    have : (fun ω => (b - ξ ω) / (b - a) * φ a + (ξ ω - a) / (b - a) * φ b) =
        fun ω => (b * φ a - a * φ b) / (b - a) + ((φ b - φ a) / (b - a)) * ξ ω := by
      funext ω; field_simp; ring
    rw [this]
    exact (integrable_const _).add (hξi.const_mul _)
  calc ∫ ω, φ (ξ ω) ∂P
      ≤ ∫ ω, ((b - ξ ω) / (b - a) * φ a + (ξ ω - a) / (b - a) * φ b) ∂P := by
        refine integral_mono_ae hφi hR ?_
        filter_upwards [hsupp] with ω hω using chord hab hφ hω
    _ = _ := by
        have : (fun ω => (b - ξ ω) / (b - a) * φ a + (ξ ω - a) / (b - a) * φ b) =
            fun ω => (b * φ a - a * φ b) / (b - a) + ((φ b - φ a) / (b - a)) * ξ ω := by
          funext ω; field_simp; ring
        rw [this, integral_add (integrable_const _) (hξi.const_mul _), integral_const,
          integral_const_mul]
        have h1 : P.real Set.univ = 1 := by simp
        simp only [NumStochOpt.Bounds.emProb, if_true, Bool.false_eq_true, if_false, h1,
          smul_eq_mul, one_mul]
        field_simp
        ring

end KMSepAux

namespace KMSepAux

lemma sum_update {r : ℕ} (φ : Fin r → ℝ → ℝ) (α : Fin r → ℝ) (i : Fin r) (w : ℝ) :
    ∑ j, φ j (Function.update α i w j) =
      φ i w + ∑ j ∈ Finset.univ.erase i, φ j (α j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma coord_convex {r : ℕ} (α β : Fin r → ℝ) (hαβ : ∀ i, α i < β i)
    (φ : Fin r → ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Icc α β) (fun x => ∑ i, φ i (x i))) (i : Fin r) :
    ConvexOn ℝ (Set.Icc (α i) (β i)) (φ i) := by
  have hmem : ∀ w ∈ Set.Icc (α i) (β i), Function.update α i w ∈ Set.Icc α β := by
    intro w hw
    constructor
    · intro j
      by_cases h : j = i
      · subst h; simpa using hw.1
      · simp [Function.update_of_ne h]
    · intro j
      by_cases h : j = i
      · subst h; simpa using hw.2
      · simp [Function.update_of_ne h, (hαβ j).le]
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  have h := hφ.2 (hmem s hs) (hmem t ht) ha hb hab
  have e : a • Function.update α i s + b • Function.update α i t =
      Function.update α i (a • s + b • t) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne h, smul_eq_mul]
      rw [← add_mul, hab, one_mul]
  simp only at h
  rw [e, sum_update, sum_update, sum_update] at h
  simp only [smul_eq_mul] at h ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith [h]

end KMSepAux

theorem solution {r : ℕ} (P : Measure (Fin r → ℝ)) [IsProbabilityMeasure P]
    (α β : Fin r → ℝ) (hαβ : ∀ i, α i < β i) (hsupp : P (Set.Icc α β)ᶜ = 0)
    (φ : Fin r → ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Icc α β) (fun x => ∑ i, φ i (x i))) :
    ∫ x, ∑ i, φ i (x i) ∂P = ∑ i, ∫ x, φ i (x i) ∂P ∧
    ∑ i, ∫ x, φ i (x i) ∂P ≤
      ∑ i, (NumStochOpt.Bounds.emProb (α i) (β i) (∫ x, x i ∂P) false * φ i (α i) +
        NumStochOpt.Bounds.emProb (α i) (β i) (∫ x, x i ∂P) true * φ i (β i)) := by
  have hbox : ∀ᵐ x ∂P, x ∈ Set.Icc α β := by
    rw [ae_iff]; simpa [Set.compl_def] using hsupp
  have hcoord : ∀ i, ∀ᵐ x ∂P, x i ∈ Set.Icc (α i) (β i) := fun i => by
    filter_upwards [hbox] with x hx using ⟨hx.1 i, hx.2 i⟩
  have hconv := KMSepAux.coord_convex α β hαβ φ hφ
  have hmeas : ∀ i, AEMeasurable (fun x : Fin r → ℝ => x i) P := fun i =>
    (measurable_pi_apply i).aemeasurable
  refine ⟨integral_finsetSum _ fun i _ =>
      KMSepAux.integrable_comp P _ (hmeas i) _ _ (hcoord i) _ (hconv i), ?_⟩
  exact Finset.sum_le_sum fun i _ =>
    KMSepAux.em_one_dim P _ (hmeas i) _ _ (hαβ i) (hcoord i) _ (hconv i)
