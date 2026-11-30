-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.thermal_aux_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.000723+00:00
-- url     : https://prove2.me/submissions/5fef60ed-7156-4d86-8852-d4675a6e12f5

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device.ThermAux
open ScalablePassiveQRAM.Device
local instance thAuxSDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thAuxSDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

lemma onQubit_herm {n : ℕ} (q : Qubit n) (A : Op Bool) (hA : A.IsHermitian) :
    (onQubit q A).IsHermitian := by
  ext u v
  simp only [onQubit, Matrix.conjTranspose_apply]
  by_cases h : ∀ r, r ≠ q → u r = v r
  · have h' : ∀ r, r ≠ q → v r = u r := fun r hr => (h r hr).symm
    rw [if_pos h', if_pos h]
    have := congrFun (congrFun hA (u q)) (v q)
    simpa [Matrix.conjTranspose_apply] using this
  · have h' : ¬ ∀ r, r ≠ q → v r = u r := fun h2 => h (fun r hr => (h2 r hr).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma number_herm {n : ℕ} (q : Qubit n) : (number q).IsHermitian := by
  apply onQubit_herm
  ext i j
  simp [outer, ket, Matrix.conjTranspose_apply]
  split_ifs <;> simp

lemma herm_real_smul {a : Type} (c : ℝ) (M : Op a) (hM : M.IsHermitian) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_smul, hM]; simp

lemma herm_list_sum {a : Type} (l : List (Op a)) (h : ∀ M ∈ l, M.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil => simp
  | cons M t ih =>
    rw [List.sum_cons]
    exact (h M (by simp)).add (ih (fun N hN => h N (by simp [hN])))

lemma hamiltonian_herm (n : ℕ) (Ω : ℝ) : (hamiltonian n Ω).IsHermitian := by
  unfold hamiltonian
  apply herm_list_sum
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨j, -, rfl⟩ := hM
  apply herm_list_sum
  intro N hN
  simp only [List.mem_map] at hN
  obtain ⟨t, -, rfl⟩ := hN
  unfold interaction
  apply herm_real_smul
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

lemma pinning_herm (n : ℕ) (Δ : ℝ) : (pinning n Δ).IsHermitian := by
  unfold pinning
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have := herm_real_smul (Δ * pinningWeight q) (number q) (number_herm q)
  push_cast at this
  exact this

lemma physical_herm (n : ℕ) (Ω Δ : ℝ) : (physicalHamiltonian n Ω Δ).IsHermitian :=
  (hamiltonian_herm n Ω).add (pinning_herm n Δ)

lemma sectorMatrix_herm (n : ℕ) (D : Database n) (A : Op (Basis n)) (hA : A.IsHermitian) :
    (sectorMatrix n D A).IsHermitian := by
  ext i j
  simp only [sectorMatrix, Matrix.conjTranspose_apply]
  have := congrFun (congrFun hA (assemble n i.1 i.2 D)) (assemble n j.1 j.2 D)
  simpa [Matrix.conjTranspose_apply] using this

lemma sector_herm (n : ℕ) (Ω Δ : ℝ) (D : Database n) :
    (sectorHamiltonian n Ω Δ D).IsHermitian :=
  sectorMatrix_herm n D _ (physical_herm n Ω Δ)

/-- the Gibbs weight `exp(-βK)` is `Bᴴ B` with `B = exp(-β/2 K)` -/
lemma exp_eq_sq {a : Type} [Fintype a] [DecidableEq a] (K : Op a) (hK : K.IsHermitian) (β : ℝ) :
    NormedSpace.exp ((-β : ℂ) • K) =
      (NormedSpace.exp (((-β/2 : ℝ) : ℂ) • K))ᴴ * NormedSpace.exp (((-β/2 : ℝ) : ℂ) • K) := by
  have hX : (((-β/2 : ℝ) : ℂ) • K)ᴴ = ((-β/2 : ℝ) : ℂ) • K := herm_real_smul _ K hK
  rw [← Matrix.exp_conjTranspose, hX, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  congr 2; push_cast; ring

lemma ptl_density {a b : Type} [Fintype a] [Fintype b] (M : Matrix (a × b) (a × b) ℂ)
    (hM : WildeQIT.IsDensityOperator M) : WildeQIT.IsDensityOperator (WildeQIT.partialTraceLeft M) := by
  obtain ⟨hP, ht⟩ := hM
  refine ⟨?_, ?_⟩
  · have he : WildeQIT.partialTraceLeft M = ∑ i : a, M.submatrix (fun k => (i,k)) (fun k => (i,k)) := by
      ext k l
      simp [WildeQIT.partialTraceLeft, Matrix.sum_apply]
    rw [he]
    exact Matrix.posSemidef_sum _ (fun i _ => hP.submatrix _)
  · rw [← ht]
    simp only [Matrix.trace, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.diag,
      Fintype.sum_prod_type]
    exact Finset.sum_comm

end ScalablePassiveQRAM.Device.ThermAux

open ScalablePassiveQRAM.Device
local instance thAuxS2Decidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thAuxS2DecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (Ω Δ β : ℝ) (D : Database n) :
    WildeQIT.IsDensityOperator (thermalAux n Ω Δ β D) := by
  unfold thermalAux
  apply ThermAux.ptl_density
  unfold gibbs
  simp only
  set K := sectorHamiltonian n Ω Δ D with hKdef
  have hK : K.IsHermitian := ThermAux.sector_herm n Ω Δ D
  set B := NormedSpace.exp (((-β/2 : ℝ) : ℂ) • K) with hB
  rw [ThermAux.exp_eq_sq K hK β, ← hB]
  have hP : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hB0 : B ≠ 0 := by
    intro h0
    have hu : IsUnit B := Matrix.isUnit_exp _
    rw [h0] at hu
    exact not_isUnit_zero hu
  have htr0 : (Bᴴ * B).trace ≠ 0 := by
    intro h
    rw [hP.trace_eq_zero_iff, Matrix.conjTranspose_mul_self_eq_zero] at h
    exact hB0 h
  have hnn : 0 ≤ (Bᴴ * B).trace := hP.trace_nonneg
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (Bᴴ * B).trace = t := by
    refine ⟨((Bᴴ * B).trace).re, ?_⟩
    apply Complex.ext <;> simp
    exact ((Complex.nonneg_iff.mp hnn).2).symm
  rw [ht] at htr0 hnn ⊢
  have htpos : 0 < t := by
    rcases (Complex.zero_le_real.mp hnn).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h]; simp) htr0
  refine ⟨?_, ?_⟩
  · have : ((t : ℂ))⁻¹ = ((t⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact hP.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr htpos.le))
  · rw [Matrix.trace_smul, ht, smul_eq_mul, inv_mul_cancel₀ htr0]
