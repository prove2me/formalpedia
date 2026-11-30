-- Prove2me | solution 1 for LindbladTolerant.Testing.time_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:54:45.033603+00:00
-- url     : https://prove2.me/submissions/73f41a3f-19e4-474d-9500-71f5a9955399

import Theorems.hex_b2.hex_3c.Thm_LindbladTolerant_Testing_upper_parameter_bounds
import Theorems.hex_74.hex_ca.Thm_LindbladTolerant_Testing_copy_count_range_bound
import Theorems.hex_7b.hex_1d.Thm_LindbladTolerant_Testing_algorithm_protocol_realization
import Theorems.hex_8b.hex_e9.Thm_LindbladTolerant_Testing_physical_ideal_algorithm_comparison
import Theorems.hex_ee.hex_ff.Thm_LindbladTolerant_Testing_ideal_algorithm_success

set_option autoImplicit false
open scoped ComplexOrder
open LindbladTolerant.Testing

theorem solution : UniformUpper := by
  intro k hk
  have hC := (copy_count_range_bound k hk).1
  obtain ⟨hA, hpar⟩ := upper_parameter_bounds k hk hC
  refine ⟨hA, ?_⟩
  intro n hn bound eps1 eps2 hb he1 he12 he2
  obtain ⟨_, hTle, hstore⟩ := hpar eps1 eps2 he1 he12
  obtain ⟨p, hadm, hq, htime, hout⟩ :=
    algorithm_protocol_realization hn hk bound eps1 eps2 hb he1 he12 he2
  refine ⟨p, hadm, hq, htime, hTle, ?_, hout, fun f h1 h2 => hstore f h1 h2⟩
  intro g hg
  have hI := ideal_algorithm_success hn hk bound eps1 eps2 hb he1 he12 he2 g hg
  have key : ∀ b : Bool, 1 - (1/32 + 1/100) ≤ idealAlgorithmProbability k bound eps1 eps2 g b →
      (2/3 : ENNReal) ≤ outputProbability p g b := by
    intro b hb'
    rw [hout g hg b]
    have h2 := physical_ideal_algorithm_comparison hn hk bound eps1 eps2 hb he1 he12 he2 g hg b
    have h3 : (2/3 : ℝ) ≤ algorithmProbability k bound eps1 eps2 g b := by
      have := (abs_le.mp h2).1; linarith
    have h4 : (2/3 : ENNReal) = ENNReal.ofReal (2/3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h4]
    exact ENNReal.ofReal_le_ofReal h3
  exact ⟨fun h => key true (hI.1 h), fun h => key false (hI.2 h)⟩
