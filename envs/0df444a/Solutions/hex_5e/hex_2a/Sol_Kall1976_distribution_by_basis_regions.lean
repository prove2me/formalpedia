-- Prove2me | solution 1 for Kall1976.distribution_by_basis_regions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:39:01.034216+00:00
-- url     : https://prove2.me/submissions/ba72331e-63fd-4f50-9e84-ed5e1ccc3e0a

import Definitions.hex_05.hex_56.Def_Kall1976_Distribution
import Theorems.hex_eb.hex_d7.Thm_Kall1976_exists_optimal_basis_of_farkas
import Theorems.hex_0d.hex_5d.Thm_Kall1976_lpValue_eq_basisValue_of_optimal
import Theorems.hex_64.hex_df.Thm_Kall1976_volume_det_affine_submatrix_eq_zero

open MeasureTheory Matrix
open scoped ENNReal

namespace Kall1976DistributionAux
open Kall1976

variable {r m n q : ℕ}

theorem continuous_A (D : AffineLP r m n) (i : Fin m) (j : Fin n) :
    Continuous (fun t => D.A t i j) := by
  classical
  set L : Fin r → Matrix (Fin m) (Fin n) ℝ :=
    fun k => D.A.linear (fun j => if k = j then 1 else 0) with hL
  have hF : ∀ t, D.A t = D.A 0 + ∑ k, t k • L k := by
    intro t
    have := congrFun D.A.decomp t
    rw [this, Pi.add_apply, add_comm, LinearMap.pi_apply_eq_sum_univ D.A.linear t]
  have : (fun t => D.A t i j) = fun t => D.A 0 i j + ∑ k, t k * L k i j := by
    funext t; rw [hF t]; simp [Matrix.sum_apply]
  rw [this]
  exact continuous_const.add (continuous_finsetSum _ fun k _ =>
    (continuous_apply k).mul continuous_const)

theorem continuous_basisMatrix (D : AffineLP r m n) (τ : Fin m → Fin n) :
    Continuous (fun t => basisMatrix D τ t) :=
  continuous_pi fun i => continuous_pi fun j => continuous_A D i (τ j)

theorem measurable_A (D : AffineLP r m n) (i : Fin m) (j : Fin n) :
    Measurable (fun t => D.A t i j) :=
  (continuous_A D i j).measurable

theorem measurable_b (D : AffineLP r m n) (i : Fin m) :
    Measurable (fun t => D.b t i) :=
  ((continuous_apply i).comp D.b.continuous_of_finiteDimensional).measurable

theorem measurable_c (D : AffineLP r m n) (j : Fin n) :
    Measurable (fun t => D.c t j) :=
  ((continuous_apply j).comp D.c.continuous_of_finiteDimensional).measurable

theorem measurable_inv_entry (D : AffineLP r m n) (τ : Fin m → Fin n) (i j : Fin m) :
    Measurable (fun t => (basisMatrix D τ t)⁻¹ i j) := by
  have hc := continuous_basisMatrix D τ
  have : (fun t => (basisMatrix D τ t)⁻¹ i j) =
      fun t => ((basisMatrix D τ t).det)⁻¹ * (basisMatrix D τ t).adjugate i j := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [this]
  exact (hc.matrix_det.measurable.inv).mul (hc.matrix_adjugate.matrix_elem i j).measurable

theorem measurable_primal (D : AffineLP r m n) (τ : Fin m → Fin n) (i : Fin m) :
    Measurable (fun t => Matrix.mulVec (basisMatrix D τ t)⁻¹ (D.b t) i) := by
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ (fun k _ => (measurable_inv_entry D τ i k).mul (measurable_b D k))

theorem measurable_dual (D : AffineLP r m n) (τ : Fin m → Fin n) (j : Fin n) :
    Measurable (fun t => D.c t j -
      ∑ k, D.c t (τ k) * ((basisMatrix D τ t)⁻¹ * D.A t) k j) := by
  refine (measurable_c D j).sub (Finset.measurable_sum _ (fun k _ => ?_))
  refine (measurable_c D (τ k)).mul ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun l _ => (measurable_inv_entry D τ k l).mul (measurable_A D l j))

theorem measurable_basisValue (D : AffineLP r m n) (τ : Fin m → Fin n) :
    Measurable (fun t => basisValue D τ t) := by
  unfold basisValue
  simp only [dotProduct]
  exact Finset.measurable_sum _ (fun k _ => (measurable_c D (τ k)).mul (measurable_primal D τ k))

theorem measurableSet_rawRegion (D : AffineLP r m n) {T : Set (Fin r → ℝ)} (hT : MeasurableSet T)
    (τ : Fin m → Fin n) : MeasurableSet (rawRegion D T τ) := by
  have : rawRegion D T τ = T ∩ (⋂ i, {t | 0 ≤ Matrix.mulVec (basisMatrix D τ t)⁻¹ (D.b t) i}) ∩
      (⋂ j, {t | 0 ≤ D.c t j - ∑ k, D.c t (τ k) * ((basisMatrix D τ t)⁻¹ * D.A t) k j}) := by
    ext t
    simp only [rawRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [this]
  exact (hT.inter (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (measurable_primal D τ i))).inter
    (MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_dual D τ j))

theorem measurableSet_basisRegion (D : AffineLP r m n) {T : Set (Fin r → ℝ)}
    (hT : MeasurableSet T) (σ : Fin q → Fin m → Fin n) (i : Fin q) :
    MeasurableSet (basisRegion D T σ i) := by
  have : {t | ∃ j : Fin q, j < i ∧ t ∈ rawRegion D T (σ j)} =
      ⋃ j, ({_t | j < i} ∩ rawRegion D T (σ j)) := by
    ext t; simp
  unfold basisRegion
  rw [this]
  exact (measurableSet_rawRegion D hT _).diff
    (MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (measurableSet_rawRegion D hT _))

theorem basisRegion_subset (D : AffineLP r m n) (T : Set (Fin r → ℝ))
    (σ : Fin q → Fin m → Fin n) (i : Fin q) :
    basisRegion D T σ i ⊆ rawRegion D T (σ i) := fun _ h => h.1

theorem basisRegion_disjoint (D : AffineLP r m n) (T : Set (Fin r → ℝ))
    (σ : Fin q → Fin m → Fin n) : Pairwise (Function.onFun Disjoint (basisRegion D T σ)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 ⟨i, h, hi.1⟩
  · exact hi.2 ⟨j, h, hj.1⟩

theorem mem_iUnion_basisRegion (D : AffineLP r m n) (T : Set (Fin r → ℝ))
    (σ : Fin q → Fin m → Fin n) (t : Fin r → ℝ) (i : Fin q) (hi : t ∈ rawRegion D T (σ i)) :
    ∃ i0, t ∈ basisRegion D T σ i0 := by
  classical
  set s := Finset.univ.filter (fun j : Fin q => t ∈ rawRegion D T (σ j))
  have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · have := s.min'_mem hs
    simpa [s] using this
  · rintro ⟨j, hj, hjr⟩
    have : s.min' hs ≤ j := s.min'_le j (by simp [s, hjr])
    exact absurd hj (not_lt.mpr this)


end Kall1976DistributionAux

open Kall1976 Kall1976DistributionAux in
theorem solution
    {r m n q : ℕ} (D : AffineLP r m n)
    (T : Set (Fin r → ℝ)) (hT : MeasurableSet T)
    (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (f : (Fin r → ℝ) → ℝ≥0∞) (_hf : Measurable f)
    (hdensity : μ = volume.withDensity f) (hsupport : ∀ᵐ t ∂μ, t ∈ T)
    (hA1b : ∀ᵐ t ∂μ,
      (∀ u : Fin m → ℝ,
        (∀ j, 0 ≤ Matrix.mulVec (D.A t).transpose u j) → 0 ≤ dotProduct (D.b t) u) ∧
      (∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) →
        Matrix.mulVec (D.A t) w = 0 → 0 ≤ dotProduct (D.c t) w))
    (hA1c : ∃ t ∈ T, ∃ τ : Fin m → Fin n,
      StrictMono τ ∧ (basisMatrix D τ t).det ≠ 0)
    (σ : Fin q → Fin m → Fin n) (_hunique : Function.Injective σ)
    (henumeration : ∀ τ : Fin m → Fin n,
      (∃ i, σ i = τ) ↔ StrictMono τ ∧ ∃ t ∈ T, (basisMatrix D τ t).det ≠ 0) :
    μ (⋃ i, basisRegion D T σ i) = ∑ i, μ (basisRegion D T σ i) ∧
    (∑ i, μ (basisRegion D T σ i)) = 1 ∧
    (∀ ξ : ℝ,
      μ {t | t ∈ T ∧
        (⊥ : EReal) < KallMayer.Recourse.LPValue (D.A t) (D.c t) (D.b t) ∧
        KallMayer.Recourse.LPValue (D.A t) (D.c t) (D.b t) ≤ (ξ : EReal)} =
      ∑ i, ∫⁻ t in {t | t ∈ basisRegion D T σ i ∧ basisValue D (σ i) t ≤ ξ},
        f t ∂volume) := by
  have hac : μ ≪ volume := hdensity ▸ withDensity_absolutelyContinuous volume f
  -- a.e. nonsingularity
  have hnull : ∀ τ : Fin m → Fin n, (∃ t0, (basisMatrix D τ t0).det ≠ 0) →
      ∀ᵐ t ∂μ, (basisMatrix D τ t).det ≠ 0 := by
    rintro τ ⟨t0, ht0⟩
    have h := Kall1976.volume_det_affine_submatrix_eq_zero D.A τ t0 ht0
    have h' : ∀ᵐ t ∂volume, t ∉ {t : Fin r → ℝ | ((D.A t).submatrix id τ).det = 0} :=
      measure_eq_zero_iff_ae_notMem.mp h
    exact hac.ae_le (h'.mono fun t ht => ht)
  obtain ⟨t0, -, τ0, -, hτ0⟩ := hA1c
  have hG0 := hnull τ0 ⟨t0, hτ0⟩
  have hGσ : ∀ᵐ t ∂μ, ∀ i, (basisMatrix D (σ i) t).det ≠ 0 := by
    rw [ae_all_iff]
    intro i
    obtain ⟨-, t1, -, ht1⟩ := (henumeration (σ i)).mp ⟨i, rfl⟩
    exact hnull _ ⟨t1, ht1⟩
  -- pointwise facts
  have hcover : ∀ t, t ∈ T →
      ((∀ u : Fin m → ℝ,
        (∀ j, 0 ≤ Matrix.mulVec (D.A t).transpose u j) → 0 ≤ dotProduct (D.b t) u) ∧
      (∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) →
        Matrix.mulVec (D.A t) w = 0 → 0 ≤ dotProduct (D.c t) w)) →
      (basisMatrix D τ0 t).det ≠ 0 → ∃ i, t ∈ basisRegion D T σ i := by
    intro t htT hb hdet
    obtain ⟨τ, hτmono, hτdet, hprim, hdual⟩ :=
      Kall1976.exists_optimal_basis_of_farkas (D.A t) (D.b t) (D.c t) hb.1 hb.2 ⟨τ0, hdet⟩
    obtain ⟨i, hi⟩ := (henumeration τ).mpr ⟨hτmono, t, htT, hτdet⟩
    subst hi
    exact mem_iUnion_basisRegion D T σ t i ⟨htT, hprim, hdual⟩
  have hvalue : ∀ t i, t ∈ basisRegion D T σ i → (basisMatrix D (σ i) t).det ≠ 0 →
      KallMayer.Recourse.LPValue (D.A t) (D.c t) (D.b t) = (basisValue D (σ i) t : EReal) := by
    intro t i hi hdet
    have hr := basisRegion_subset D T σ i hi
    exact Kall1976.lpValue_eq_basisValue_of_optimal (D.A t) (D.b t) (D.c t) (σ i) hdet hr.2.1 hr.2.2
  have hmeasB := measurableSet_basisRegion D hT σ
  have hdisj := basisRegion_disjoint D T σ
  have hunion : μ (⋃ i, basisRegion D T σ i) = ∑ i, μ (basisRegion D T σ i) := by
    rw [measure_iUnion hdisj hmeasB, tsum_fintype]
  refine ⟨hunion, ?_, ?_⟩
  · rw [← hunion]
    have hae : ∀ᵐ t ∂μ, t ∈ ⋃ i, basisRegion D T σ i := by
      filter_upwards [hsupport, hA1b, hG0] with t h1 h2 h3
      obtain ⟨i, hi⟩ := hcover t h1 h2 h3
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    rw [measure_congr (show (⋃ i, basisRegion D T σ i : Set (Fin r → ℝ)) =ᵐ[μ] Set.univ from
      hae.mono fun t ht => propext ⟨fun _ => trivial, fun _ => ht⟩), measure_univ]
  · intro ξ
    set S : Fin q → Set (Fin r → ℝ) :=
      fun i => {t | t ∈ basisRegion D T σ i ∧ basisValue D (σ i) t ≤ ξ} with hS
    have hmeasS : ∀ i, MeasurableSet (S i) := fun i =>
      (hmeasB i).inter (measurableSet_le (measurable_basisValue D (σ i)) measurable_const)
    have hdisjS : Pairwise (Function.onFun Disjoint S) := fun i j hij =>
      (hdisj hij).mono (fun _ h => h.1) (fun _ h => h.1)
    have hrhs : ∑ i, ∫⁻ t in S i, f t ∂volume = μ (⋃ i, S i) := by
      rw [measure_iUnion hdisjS hmeasS, tsum_fintype]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hdensity, withDensity_apply f (hmeasS i)]
    show _ = ∑ i, ∫⁻ t in S i, f t ∂volume
    rw [hrhs]
    apply measure_congr
    filter_upwards [hsupport, hA1b, hG0, hGσ] with t h1 h2 h3 h4
    apply propext
    constructor
    · rintro ⟨-, -, hle⟩
      obtain ⟨i, hi⟩ := hcover t h1 h2 h3
      rw [hvalue t i hi (h4 i)] at hle
      exact Set.mem_iUnion.mpr ⟨i, hi, EReal.coe_le_coe_iff.mp hle⟩
    · intro ht
      obtain ⟨i, hi, hle⟩ := Set.mem_iUnion.mp ht
      have hv := hvalue t i hi (h4 i)
      refine ⟨(basisRegion_subset D T σ i hi).1, ?_, ?_⟩
      · rw [hv]; exact EReal.bot_lt_coe _
      · rw [hv]; exact EReal.coe_le_coe_iff.mpr hle

