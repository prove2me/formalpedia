-- Prove2me | solution 1 for AllRLorentzKKTHamming.r3_clean_s0_3_all_Phi
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:46:12.773779+00:00
-- url     : https://prove2.me/submissions/814cbf0a-d662-4ddc-b6da-c9bcd17e647d

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution (N : Int) (hN : 7276 ≤ N) :
    -- With s0 = 3, p2 = 52448/100000: c_tz * p2 = 3278 / 1000.
    -- cS = 9 - 2*(3278/1000) = 2444 / 1000.
    -- At Phi = N / 10000:
    --   cE * 10^7 = (-4*N + 6556*N/1000)*10^3 - 9/2 * 10^7 = 2556*N - 45000000
    --   c1 * 10^11 = N*(6*N - 10000)*1000 - 3278*N^2 = 2722*N^2 - 10000000*N
    -- Check 4 * (cS*1000) * (c1*10^11) - (cE*10^7)^2 > 0!
    -- Wait: (cE*10^7)^2 has scale 10^14; 4*(cS*1000)*(c1*10^11) has scale 10^14!
    let cE_sc : Int := 2556 * N - 45000000
    let c1_sc : Int := 2722 * (N * N) - 10000000 * N
    cE_sc * cE_sc < 4 * 2444 * c1_sc := by
  intro cE_sc c1_sc
  obtain ⟨m, hm⟩ : ∃ m : Int, N = 7276 + m ∧ 0 ≤ m := ⟨N - 7276, by omega, by omega⟩
  obtain ⟨rfl, hm0⟩ := hm
  have e : 4 * 2444 * c1_sc - cE_sc * cE_sc = 20077136 * (m * m) + 424442483072 * m + 356393415936 := by
    simp only [cE_sc, c1_sc]; grind
  have := Int.mul_nonneg hm0 hm0
  omega
