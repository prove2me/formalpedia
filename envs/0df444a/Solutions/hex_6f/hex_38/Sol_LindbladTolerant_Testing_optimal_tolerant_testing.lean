-- Prove2me | solution 1 for LindbladTolerant.Testing.optimal_tolerant_testing
-- status  : ACCEPTED   (prove)
-- author  : @Mr Robbins
-- created : 2026-11-23T03:34:51.873329+00:00
-- url     : https://prove2.me/submissions/0f84ce74-e730-4d7c-b769-18fbf8ef708a

import Definitions.hex_69.hex_6f.Def_LindbladTolerant_Testing_algorithm
import Theorems.hex_8b.hex_e8.Thm_LindbladTolerant_Testing_time_upper_bound
import Theorems.hex_cb.hex_43.Thm_LindbladTolerant_Testing_time_lower_bound

set_option autoImplicit false
open scoped ComplexOrder

theorem solution : LindbladTolerant.Testing.UniformUpper ∧
    LindbladTolerant.Testing.UniformLower := by
  exact ⟨LindbladTolerant.Testing.time_upper_bound,
    LindbladTolerant.Testing.time_lower_bound⟩
