-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_ten_bitflip_iso
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:19:54.612696+00:00
-- url     : https://prove2.me/submissions/427e9c22-157f-45f5-9e14-99eb0a3a9b97

theorem solution (w c : Nat) :
    (w + 1 + c) % 2 ≠ (w + c) % 2 ∧ (w + 1) % 2 ≠ w % 2 := by
  exact ⟨by omega, by omega⟩
