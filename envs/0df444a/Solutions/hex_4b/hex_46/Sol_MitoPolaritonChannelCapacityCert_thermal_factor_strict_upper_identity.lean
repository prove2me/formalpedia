-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.thermal_factor_strict_upper_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:12:33.109426+00:00
-- url     : https://prove2.me/submissions/f60b1b04-baab-41b5-9ac8-616ab15822ee

theorem solution (E D e : Int)
    (he : 0 < e) :
    (D - e) + (E - 1) * D = E * D - e /\
    E * D - e < E * D := by
  have h1 : (E - 1) * D = E * D - D := by
    rw [Int.sub_mul, Int.one_mul]
  exact ⟨by omega, by omega⟩
