-- Prove2me | solution 1 for QuantumWassersteinQEC.schmidt_00_up_involution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:51:50.870499+00:00
-- url     : https://prove2.me/submissions/2f94b53e-3b75-4015-a4df-8dd4c430b2d2

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (a b p_num N : Int)
    (ha : a * a = N - p_num) (hb : b * b = p_num) :
    (-a) * (-a) + b * b = N ∧ (-a) * b + b * a = 0 := by
  have h1 : (-a) * (-a) = a * a := by
    rw [Int.neg_mul_neg]
  have h2 : (-a) * b + b * a = 0 := by
    rw [Int.neg_mul, Int.mul_comm b a, Int.add_left_neg]
  exact ⟨by omega, h2⟩
