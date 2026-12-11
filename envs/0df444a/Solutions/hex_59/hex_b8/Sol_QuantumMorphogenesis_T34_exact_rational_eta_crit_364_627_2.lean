-- Prove2me | solution 2 for QuantumMorphogenesis.T34_exact_rational_eta_crit_364_627
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:26:19.148909+00:00
-- url     : https://prove2.me/submissions/70f01b38-97c6-403b-b920-7c03eedaa34b

theorem solution :
    (1456 : Int) * 627 = 364 * 2508 ∧
    5805 * 627 < 364 * 10000 ∧
    364 * 10000 < 5806 * 627 :=
  ⟨by omega, by omega, by omega⟩
