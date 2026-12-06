-- Prove2me | solution 1 for HodgeComputer.SymmetricSexticResidual.normalChart_residue_solvable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:42.689683+00:00
-- url     : https://prove2.me/submissions/20ad239f-8a23-43a7-a15f-41c94a7ad8c4

import Theorems.hex_79.hex_9e.Thm_HodgeComputer_SymmetricSexticResidual_certificate
import Theorems.hex_18.hex_5e.Thm_HodgeComputer_Verify_exists_normalized
import Theorems.hex_62.hex_94.Thm_HodgeComputer_NormalChart_residue_eq_divergenceNumerator
import Mathlib.Tactic
import Definitions.hex_df.hex_b2.Def_HodgeComputerSymmetricSexticResidual
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.SymmetricSexticResidual

private theorem scaledDivergence (P D : AmbientPoly 5) (N : Fin 6 → AmbientPoly 5) :
    divergenceNumerator (P*D) (fun i => P*N i) = P^2 * divergenceNumerator D N := by
  have expand (B : AmbientPoly 5) (V : Fin 6 → AmbientPoly 5) :
      divergenceNumerator B V = ∑ i, (B * MvPolynomial.pderiv i (V i) - MvPolynomial.pderiv i B * V i) := by
    unfold divergenceNumerator divergence directional
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  rw [expand, expand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
  ring

private theorem normalChartFromSexticCertificate (F A : AmbientPoly 5) (cert : HasCertificate (n := 5) F A 6 1) :
    ∃ (S : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) (Q : AmbientPoly 5),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 1)) ∧
      NormalChart.residue F A S W = F * Q := by
  obtain ⟨D,N,Q,h⟩ := cert
  have h' : Verify F A 6 1 D N Q := h
  obtain ⟨M,hM,hdir,hdiv⟩ := HodgeComputer.Verify.exists_normalized h' (by decide) (by decide)
  have eqD : directional F M = A * D := by simpa using hdir
  have eqQ : divergenceNumerator D M = F * Q := by simpa using hdiv
  let P := NormalChart.normal F
  refine ⟨D, fun j => M j.succ, P^2 * Q, hM.denominator_ne_zero,
    hM.denominator_homogeneous, hM.denominator_legal, ?_, ?_⟩
  · intro j m hm
    have deg := hM.numerator_homogeneous j.succ hm
    have hn : m.degree = D.totalDegree + 1 := by omega
    simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hn
  · have hn : NormalChart.numerator F A D (fun j => M j.succ) = fun i => P * M i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change A * D - _ = MvPolynomial.pderiv 0 F * M 0
        unfold directional at eqD
        rw [Fin.sum_univ_succ] at eqD
        linear_combination -eqD
      · rfl
    rw [HodgeComputer.NormalChart.residue_eq_divergenceNumerator,hn]
    change divergenceNumerator (P * D) (fun i => P * M i) = _
    rw [scaledDivergence,eqQ]
    ring


theorem solution :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 1)) ∧
      NormalChart.residue F A S W = F * Q :=
  normalChartFromSexticCertificate F A HodgeComputer.SymmetricSexticResidual.certificate
