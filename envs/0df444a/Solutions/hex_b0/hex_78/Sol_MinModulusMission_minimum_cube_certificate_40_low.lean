-- Prove2me | solution 1 for MinModulusMission.minimum_cube_certificate_40_low
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T11:10:54.400199+00:00
-- url     : https://prove2.me/submissions/59c7e13d-5491-428f-8355-f878ea599b84

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
namespace MinimumCubeFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part40_low_0 : cert 40 0 = true := by decide +kernel
theorem part40_low_1 : cert 40 1 = true := by decide +kernel
theorem part40_low_2 : cert 40 2 = true := by decide +kernel
theorem part40_low_3 : cert 40 3 = true := by decide +kernel
theorem part40_low_4 : cert 40 4 = true := by decide +kernel
theorem part40_low_5 : cert 40 5 = true := by decide +kernel
theorem part40_low_6 : cert 40 6 = true := by decide +kernel
theorem part40_low_7 : cert 40 7 = true := by decide +kernel
theorem slice40_low (b : ℕ) (hlo : 0 ≤ b) (hhi : b < 8) : MinimumCubeFinite.cert 40 b = true := by
  interval_cases b
  · exact part40_low_0
  · exact part40_low_1
  · exact part40_low_2
  · exact part40_low_3
  · exact part40_low_4
  · exact part40_low_5
  · exact part40_low_6
  · exact part40_low_7
#print axioms slice40_low
end MinimumCubeFinite

theorem solution (b : ℕ) (hlo : 0 ≤ b) (hhi : b < 8) : MinimumCubeFinite.cert 40 b = true := by
  exact MinimumCubeFinite.slice40_low b hlo hhi

#print axioms solution
