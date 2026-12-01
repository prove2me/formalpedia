-- Prove2me | solution 1 for ChanceStateCtrl.PDE.isDirichletSol_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:03:28.684019+00:00
-- url     : https://prove2.me/submissions/60bef871-5ead-4247-aa14-bb75a90d5a88

import Mathlib
import Definitions.hex_27.hex_ca.Def_ChanceStateCtrl_PDE_Model
import Theorems.hex_64.hex_39.Thm_ChanceStateCtrl_PDE_veryWeakHarmonic_eq_zero

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff Convolution

namespace ChanceStateCtrl.PDE.DirUniqAux


variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The `i`-th unit vector. -/
local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

theorem multiIndexList_single (i : Fin d) :
    HunterPDE.Shared.multiIndexList (Pi.single i 1 : Fin d → ℕ) = [i] := by
  unfold HunterPDE.Shared.multiIndexList
  rw [show [i] = List.replicate 1 i from rfl, List.eq_replicate_iff]
  constructor
  · rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Fin.sum_univ_def]
    simp
  · intro b hb
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    by_contra hne
    exact hj (by simp [hne])

theorem multiDeriv_single (u : E → ℝ) (i : Fin d) :
    HunterPDE.Shared.multiDeriv u (Pi.single i 1) = HunterPDE.Shared.partialDeriv u i := by
  unfold HunterPDE.Shared.multiDeriv
  rw [multiIndexList_single]
  rfl

theorem contDiff_dir {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x v) :=
  ((contDiff_infty_iff_fderiv.1 hψ).2).clm_apply contDiff_const

theorem hasCompactSupport_dir {ψ : E → ℝ} (hψ : HasCompactSupport ψ) (v : E) :
    HasCompactSupport (fun x => fderiv ℝ ψ x v) := by
  apply (hψ.fderiv ℝ).mono'
  intro x hx
  apply subset_tsupport
  intro h
  apply hx
  simp [h]

theorem tsupport_dir_subset (ψ : E → ℝ) (v : E) :
    tsupport (fun x => fderiv ℝ ψ x v) ⊆ tsupport ψ := by
  refine subset_trans ?_ (tsupport_fderiv_subset ℝ (f := ψ))
  apply closure_mono
  intro x hx h
  apply hx
  simp [h]

theorem isTestFunction_partialDeriv {D : Set E} {φ : E → ℝ}
    (hφ : HunterPDE.Shared.IsTestFunction D φ) (i : Fin d) :
    HunterPDE.Shared.IsTestFunction D (HunterPDE.Shared.partialDeriv φ i) :=
  ⟨contDiff_dir hφ.1 _, hasCompactSupport_dir hφ.2.1 _,
    (tsupport_dir_subset φ _).trans hφ.2.2⟩

theorem continuous_partialDeriv {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Continuous (HunterPDE.Shared.partialDeriv φ i) :=
  (contDiff_dir hφ _).continuous

/-- The Laplacian `Δφ = ∑ᵢ ∂ᵢ∂ᵢφ` in terms of `partialDeriv`. -/
noncomputable def lap (φ : E → ℝ) (x : E) : ℝ :=
  ∑ i, HunterPDE.Shared.partialDeriv (HunterPDE.Shared.partialDeriv φ i) i x

theorem bdd_of_test {D : Set E} {φ : E → ℝ} (hφ : HunterPDE.Shared.IsTestFunction D φ) :
    ∃ C, ∀ x, ‖φ x‖ ≤ C :=
  hφ.1.continuous.bounded_above_of_compact_support hφ.2.1

theorem integrable_mul_test {D : Set E} (hDbdd : Bornology.IsBounded D) {f φ : E → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hφ : HunterPDE.Shared.IsTestFunction D φ) :
    Integrable (fun x => f x * φ x) (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.2 hDbdd.measure_lt_top.ne
  have hf1 : Integrable f (volume.restrict D) := hf.integrable one_le_two
  obtain ⟨C, hC⟩ := bdd_of_test hφ
  exact hf1.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hC)

/-- The weak form of `−Δy = F` tested against `φ` gives `∫_D y Δφ = −∫_D F φ`. -/
theorem dirichlet_weak_lap {D : Set E} (hDbdd : Bornology.IsBounded D)
    {F y : E → ℝ} (hsol : ChanceStateCtrl.PDE.IsDirichletSol D F y) {φ : E → ℝ}
    (hφ : HunterPDE.Shared.IsTestFunction D φ) :
    ∫ x in D, y x * lap φ x = -∫ x in D, F x * φ x := by
  obtain ⟨-, -, hyL2, G, hG, hweak⟩ := hsol
  rw [← hweak φ hφ]
  have h1 : ∀ i, ∫ x in D, G i x * HunterPDE.Shared.partialDeriv φ i x =
      -∫ x in D, y x * HunterPDE.Shared.partialDeriv (HunterPDE.Shared.partialDeriv φ i) i x := by
    intro i
    have := (hG i).2.2.2 _ (isTestFunction_partialDeriv hφ i)
    rw [this, multiDeriv_single, Finset.sum_pi_single']
    simp
  rw [integral_finsetSum _ (fun i _ =>
    integrable_mul_test hDbdd (hG i).1 (isTestFunction_partialDeriv hφ i))]
  simp_rw [h1, Finset.sum_neg_distrib]
  unfold lap
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_mul_test hDbdd hyL2
    (isTestFunction_partialDeriv (isTestFunction_partialDeriv hφ i) i)), neg_neg]

end ChanceStateCtrl.PDE.DirUniqAux

open ChanceStateCtrl.PDE.DirUniqAux in
theorem solution {d : ℕ} (hd : 0 < d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {F y₁ y₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : ChanceStateCtrl.PDE.IsDirichletSol D F y₁) (h₂ : ChanceStateCtrl.PDE.IsDirichletSol D F y₂) :
    ∀ x ∈ closure D, y₁ x = y₂ x := by
  have hw : ∀ x ∈ closure D, (fun x => y₁ x - y₂ x) x = 0 := by
    apply ChanceStateCtrl.PDE.veryWeakHarmonic_eq_zero hd hDopen hDbdd (h₁.1.sub h₂.1)
    · intro x hx
      simp [h₁.2.1 x hx, h₂.2.1 x hx]
    · intro φ hφ
      have e1 := dirichlet_weak_lap hDbdd h₁ hφ
      have e2 := dirichlet_weak_lap hDbdd h₂ hφ
      unfold lap at e1 e2
      have i1 : Integrable (fun x => y₁ x * ∑ i, HunterPDE.Shared.partialDeriv
          (HunterPDE.Shared.partialDeriv φ i) i x) (volume.restrict D) := by
        simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun i _ => integrable_mul_test hDbdd h₁.2.2.1
          (isTestFunction_partialDeriv (isTestFunction_partialDeriv hφ i) i)
      have i2 : Integrable (fun x => y₂ x * ∑ i, HunterPDE.Shared.partialDeriv
          (HunterPDE.Shared.partialDeriv φ i) i x) (volume.restrict D) := by
        simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun i _ => integrable_mul_test hDbdd h₂.2.2.1
          (isTestFunction_partialDeriv (isTestFunction_partialDeriv hφ i) i)
      have : (fun x => (y₁ x - y₂ x) * ∑ i, HunterPDE.Shared.partialDeriv
          (HunterPDE.Shared.partialDeriv φ i) i x) = fun x => y₁ x * ∑ i,
          HunterPDE.Shared.partialDeriv (HunterPDE.Shared.partialDeriv φ i) i x - y₂ x * ∑ i,
          HunterPDE.Shared.partialDeriv (HunterPDE.Shared.partialDeriv φ i) i x := by
        funext x; ring
      simp only [Pi.sub_apply]
      rw [this, integral_sub i1 i2, e1, e2, sub_self]
  intro x hx
  have := hw x hx
  linarith
