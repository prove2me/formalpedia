-- Prove2me | solution 1 for QuantumMolecularMotors.T10_second_law_efficiency_below_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:15:08.029615+00:00
-- url     : https://prove2.me/submissions/77c6d2ab-1f07-4bb3-8a49-9423d02652b6

theorem solution (fL dmu : Int) (hf : 0 < fL) (hlt : fL < dmu) :
    0 < fL ∧ fL < dmu ∧ 0 < dmu - fL := by
  exact ⟨by omega, by omega, by omega⟩
