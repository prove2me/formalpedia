-- Prove2me | solution 1 for HKOT23.measuredBatchLaw_circuit_seed
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:30:35.70511+00:00
-- url     : https://prove2.me/submissions/3535b41c-4400-441a-ac98-8e72d0fc15b9

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Theorems.hex_3f.hex_30.Thm_HKOT23_measuredBatchLaw_finite_seed

set_option autoImplicit false
open QAlgorithms Matrix MeasureTheory HKOT23
open scoped ENNReal
open Classical in
theorem solution
    {b m h : ℕ} (P : PureTomography b m)
    (seed : Qubits P.seedBits ≃ (Fin m → Qubits h))
    (V : Qubits h → Matrix.unitaryGroup (Fin (2^b)) ℂ)
    (μ : Measure (Matrix.unitaryGroup (Fin (2^b)) ℂ)) [IsProbabilityMeasure μ]
    (hμ : μ = (Fintype.card (Qubits h):ℝ≥0∞)⁻¹ • ∑ r : Qubits h, Measure.dirac (V r))
    (u : EuclideanSpace ℂ (Qubits b)) (hu : ‖u‖=1) :
    let F := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)
    let X := Fin m → Matrix.unitaryGroup (Fin (2^b)) ℂ × Fin (2^b)
    ∀ (E : Set X), MeasurableSet E →
      Measurable (fun z => ENNReal.ofReal (singleBornWeight (F u) z)) →
      (∀ r j x, singleBornWeight (F u) (V (seed r j),bitsEquivFin b x) =
        Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) x)) →
      (measuredBatchLaw m μ (F u)).real E =
        (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ *
          ∑ r : Qubits P.seedBits, ∑ x : Fin m → Qubits b,
            if (fun j => (V (seed r j),bitsEquivFin b (x j))) ∈ E
            then ∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j)) else 0 := by
  classical
  intro F X E hE hmeas hbasis
  let c : ℝ≥0∞ := (Fintype.card (Qubits h):ℝ≥0∞)⁻¹
  let S := Fin m → Qubits h × Fin (2^b)
  let J := Qubits P.seedBits × (Fin m → Qubits b)
  let record (a : S) : X := fun j => (V (a j).1,(a j).2)
  let mass (a : S) : ℝ≥0∞ :=
    ∏ j, c * ENNReal.ofReal (singleBornWeight (F u) (record a j))
  let e : J ≃ S :=
    { toFun := fun t j => (seed t.1 j,bitsEquivFin b (t.2 j))
      invFun := fun a => (seed.symm (fun j => (a j).1),fun j => (bitsEquivFin b).symm (a j).2)
      left_inv := by
        intro t
        apply Prod.ext
        · exact seed.symm_apply_apply t.1
        · funext j
          exact (bitsEquivFin b).symm_apply_apply (t.2 j)
      right_inv := by
        intro a
        funext j
        apply Prod.ext
        · exact congrFun (seed.apply_symm_apply (fun j => (a j).1)) j
        · exact (bitsEquivFin b).apply_symm_apply (a j).2 }
  have hc : c ≠ ∞ := by
    have hcpos : 0 < Fintype.card (Qubits h) :=
      Fintype.card_pos
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hcpos.ne')
  have hm (a : S) : mass a ≠ ∞ := by
    apply ENNReal.prod_ne_top
    intro j _
    exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  have hcard : Fintype.card (Qubits P.seedBits) = Fintype.card (Qubits h)^m := by
    simpa [Fintype.card_fun] using Fintype.card_congr seed
  have hb (t : J) : (mass (e t)).toReal =
      (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ *
      ∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ u.ofLp) (t.2 j)) := by
    dsimp only [mass, record]
    simp only [ENNReal.toReal_prod, ENNReal.toReal_mul]
    have hn (j : Fin m) : 0 ≤ singleBornWeight (F u) (V (seed t.1 j),bitsEquivFin b (t.2 j)) := by
      rw [hbasis]
      exact Complex.normSq_nonneg _
    simp only [e, Equiv.coe_fn_mk, ENNReal.toReal_ofReal (hn _), hbasis, Finset.prod_mul_distrib]
    congr 1
    · simp [c, hcard, Finset.prod_const, inv_pow]
    · apply Finset.prod_congr rfl
      intro j _
      exact ENNReal.toReal_ofReal (Complex.normSq_nonneg _)
  have hlaw : measuredBatchLaw m μ (F u) =
      ∑ a : S, mass a • Measure.dirac (record a) :=
    measuredBatchLaw_finite_seed V c μ hμ _ (by simpa using hu) hmeas
  have hentry (a : S) : (mass a • Measure.dirac (record a)) E =
      if record a ∈ E then mass a else 0 := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
    by_cases hmem : record a ∈ E <;> simp [hmem]
  rw [hlaw, measureReal_def, Measure.finsetSum_apply]
  simp_rw [hentry]
  rw [ENNReal.toReal_sum]
  · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro x _
    have ht : record (e (r,x)) = fun j => (V (seed r j),bitsEquivFin b (x j)) := rfl
    rw [ht]
    by_cases hmem : (fun j => (V (seed r j),bitsEquivFin b (x j))) ∈ E
    · simp [hmem, hb (r,x)]
    · simp [hmem]
  · intro a _
    by_cases hmem : record a ∈ E <;> simp [hmem, hm a]
