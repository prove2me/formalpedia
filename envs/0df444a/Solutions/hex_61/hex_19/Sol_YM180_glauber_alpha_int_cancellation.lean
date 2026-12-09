-- Prove2me | solution 1 for YM180.glauber_alpha_int_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:41:54.172405+00:00
-- url     : https://prove2.me/submissions/6883e7de-3763-4cd5-b10f-0a9a7abb5f28

import Theorems.hex_39.hex_33.Thm_YM180_mul_sub_c

open YM180

theorem solution (c_lead m_term a_int D : Nat) (h : a_int ≤ D) :
    c_lead * (D - a_int) + (m_term + a_int * c_lead) = c_lead * D + m_term := by
  rw [Nat.mul_comm a_int c_lead]
  rw [Nat.add_comm m_term (c_lead * a_int)]
  rw [← Nat.add_assoc (c_lead * (D - a_int)) (c_lead * a_int) m_term]
  rw [mul_sub_c c_lead D a_int h]
