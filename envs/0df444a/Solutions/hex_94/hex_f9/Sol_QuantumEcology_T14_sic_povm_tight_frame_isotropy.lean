-- Prove2me | solution 1 for QuantumEcology.T14_sic_povm_tight_frame_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:16:40.181331+00:00
-- url     : https://prove2.me/submissions/72c07b12-08f9-4c23-b5f3-54c8ab17f40d

theorem solution :
    ((1 : Int)*1 + 1*1 + (-1)*(-1) + (-1)*(-1) = 4) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*1 + (-1)*(-1) = 0) ∧
    ((1 : Int)*1 + 1*(-1) + (-1)*(-1) + (-1)*1 = 0) ∧
    ((1 : Int)*1 + (-1)*(-1) + 1*(-1) + (-1)*1 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide⟩
