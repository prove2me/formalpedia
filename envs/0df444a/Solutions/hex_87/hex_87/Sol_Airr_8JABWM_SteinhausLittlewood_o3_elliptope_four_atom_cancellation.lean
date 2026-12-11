-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.o3_elliptope_four_atom_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:14:50.030904+00:00
-- url     : https://prove2.me/submissions/694f244f-38f2-4e37-b699-97214be1256c

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution
    (lam_p lam_m u1 u2 u3 ip1 ip2 ip3 im1 im2 im3 : Int) :
    -- Conjugate pairing kills imaginary parts:
    (ip1 + (-ip1) = 0 ∧ ip2 + (-ip2) = 0 ∧ ip3 + (-ip3) = 0) ∧
    (im1 + (-im1) = 0 ∧ im2 + (-im2) = 0 ∧ im3 + (-im3) = 0) ∧
    -- Convex weights (lam_m, lam_p) kill real parts:
    (lam_m * (lam_p * u1) + lam_p * (-(lam_m * u1)) = 0 ∧
     lam_m * (lam_p * u2) + lam_p * (-(lam_m * u2)) = 0 ∧
     lam_m * (lam_p * u3) + lam_p * (-(lam_m * u3)) = 0) := by
  have h1 : lam_m * (lam_p * u1) = lam_p * (lam_m * u1) := by
    rw [← Int.mul_assoc, Int.mul_comm lam_m lam_p, Int.mul_assoc]
  have h2 : lam_m * (lam_p * u2) = lam_p * (lam_m * u2) := by
    rw [← Int.mul_assoc, Int.mul_comm lam_m lam_p, Int.mul_assoc]
  have h3 : lam_m * (lam_p * u3) = lam_p * (lam_m * u3) := by
    rw [← Int.mul_assoc, Int.mul_comm lam_m lam_p, Int.mul_assoc]
  have hn1 : lam_p * (-(lam_m * u1)) = -(lam_p * (lam_m * u1)) := Int.mul_neg lam_p (lam_m * u1)
  have hn2 : lam_p * (-(lam_m * u2)) = -(lam_p * (lam_m * u2)) := Int.mul_neg lam_p (lam_m * u2)
  have hn3 : lam_p * (-(lam_m * u3)) = -(lam_p * (lam_m * u3)) := Int.mul_neg lam_p (lam_m * u3)
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega⟩⟩
