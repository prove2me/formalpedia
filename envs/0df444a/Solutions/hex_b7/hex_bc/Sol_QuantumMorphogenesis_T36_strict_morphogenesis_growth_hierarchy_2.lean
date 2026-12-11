-- Prove2me | solution 2 for QuantumMorphogenesis.T36_strict_morphogenesis_growth_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:26:46.769569+00:00
-- url     : https://prove2.me/submissions/17155b70-4569-4d5b-84e4-2316dfe138b1

theorem solution :
    (-70 : Int) < 0 ∧ (0 : Int) < 133 ∧ (133 : Int) < 190 :=
  ⟨by omega, by omega, by omega⟩
