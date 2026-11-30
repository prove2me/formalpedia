-- Prove2me | solution 1 for GL2QFT.Circuits.dgate_circuit_matrix_identity
-- status  : ACCEPTED   (disprove)
-- author  : @marozols
-- created : 2026-11-30T01:53:36.65692+00:00
-- url     : https://prove2.me/submissions/d78fb06f-39db-4143-b7d0-e7bba290d2a4

import Definitions.hex_70.hex_71.Def_GL2QFT_Circuits_DgateStages

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement.AGammaGates Polynomial

namespace GaussSignCounterexample

private theorem fieldData_three : ∃ D : FieldData, D.q = 3 := by
  let f : (ZMod 3)[X] := X
  have hf : f.Monic := monic_X
  have hi : Irreducible f := irreducible_X
  have hdeg : f.natDegree = 1 := natDegree_X
  have : Fact (Irreducible f) := ⟨hi⟩
  let K := AdjoinRoot f
  have : Module.Finite (ZMod 3) K := (AdjoinRoot.powerBasis' hf).finite
  have : Finite K := Module.finite_of_finite (ZMod 3)
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
      (AdjoinRoot.powerBasis' hf).finrank, AdjoinRoot.powerBasis'_dim, hdeg, pow_one]
  have : CharP K 3 := (Algebra.charP_iff (ZMod 3) K 3).mp inferInstance
  let E := FiniteField.Extension K 3 2
  let B := Field.powerBasisOfFiniteOfSeparable K E
  let F := minpoly K B.gen
  have hF : F.Monic := minpoly.monic B.isIntegral_gen
  have hI : Irreducible F := minpoly.irreducible B.isIntegral_gen
  have hN : F.natDegree = 2 := by
    rw [show F.natDegree = B.dim from B.natDegree_minpoly, ← B.finrank]
    exact FiniteField.finrank_extension K 3 2
  have : Fact (Irreducible F) := ⟨hI⟩
  let L := AdjoinRoot F
  have : Module.Finite K L := (AdjoinRoot.powerBasis' hF).finite
  have : Finite L := Module.finite_of_finite K
  let : Fintype L := Fintype.ofFinite _
  have hL : Fintype.card L = 3 ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := K), hc, (AdjoinRoot.powerBasis' hF).finrank,
      AdjoinRoot.powerBasis'_dim, hN]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  refine ⟨⟨3, Nat.prime_three, 1, by decide, f, hf, hi, hdeg, F, hF, hI, hN, (u : L), ?_⟩, rfl⟩
  rw [orderOf_units, hu, Nat.card_eq_fintype_card, Fintype.card_units, hL]
  norm_num

private theorem wrong_entry (D : FieldData) :
    let x : DgateSource D := (0,some 0)
    (dgateUncomputeMat D * (frameMat (A := DgateSource D) (gaussPhase D) * dgateComputeMat D)) x x =
      -1 := by
  let x : DgateSource D := (0,some 0)
  have hs : dgateSign D x = -1 := by
    simp [dgateSign, x, FieldData.chi]
  change (dgateUncomputeMat D * (frameMat (A := DgateSource D) (gaussPhase D) * dgateComputeMat D)) x x = -1
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, dgateWork D x)]
  · simp only [dgateUncomputeMat, Matrix.of_apply, hs, Matrix.mul_apply]
    rw [Finset.sum_eq_single (x, dgateWork D x)]
    · simp [frameMat, gaussPhase, dgateComputeMat, dgateWork, x, dgateSign, FieldData.chi]
    · intro j _ hj
      simp [dgateComputeMat, hj]
    · simp
  · intro j _ hj
    simp [dgateUncomputeMat, hj]
  · simp

end GaussSignCounterexample
open GaussSignCounterexample

theorem solution : ¬ (∀ D : FieldData,
    dgateUncomputeMat D * (frameMat (A := DgateSource D) (gaussPhase D) * dgateComputeMat D) =
      subMat (Dgate D)) := by
  intro h
  obtain ⟨D, _⟩ := fieldData_three
  let x : DgateSource D := (0, some 0)
  have hentry := congrFun (congrFun (h D) x) x
  have hm := wrong_entry D
  change _ = (-1 : ℂ) at hm
  rw [show (subMat (Dgate D)) x x = 1 by simp [subMat, Dgate, x]] at hentry
  exact (by norm_num : (-1 : ℂ) ≠ 1) (hm.symm.trans hentry)
