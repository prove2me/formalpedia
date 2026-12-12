-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l1_zeno_monotonicity_derivative_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:46:42.658032+00:00
-- url     : https://prove2.me/submissions/683e2953-52b4-4c78-8420-e09d103543c7

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_aa.hex_a0.Thm_NonCommutativeEvolutionaryDynamics_int_sq_nonneg

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om mu xi : Int)
    (hxi : 0 < xi) (hmu : 0 ≤ mu)
    (hD : 0 < s * s - xi * xi - 2 * mu * xi)
    (hgp : (xi + 2 * mu) * (s * s - xi * xi - 2 * mu * xi) ≤ 4 * Om * Om * xi) :
    0 < 4 * Om * Om * (s * s + xi * xi)
        - (s * s - xi * xi - 2 * mu * xi) * (s * s - xi * xi - 2 * mu * xi) := by
  let D : Int := s * s - xi * xi - 2 * mu * xi
  have hDpos : 0 < D := hD
  have h1 : D ≤ 4 * Om * Om := by
    have hdiff : (xi + 2 * mu) * D - xi * D = 2 * mu * D := by rw [Int.add_mul]; omega
    have hnn : 0 ≤ 2 * mu * D := Int.mul_nonneg (by omega) (by omega)
    have hcomm : 4 * Om * Om * xi = xi * (4 * Om * Om) := Int.mul_comm _ _
    have hle : xi * D ≤ xi * (4 * Om * Om) := by
      have hgp' : (xi + 2 * mu) * D ≤ 4 * Om * Om * xi := hgp
      omega
    exact if h : D ≤ 4 * Om * Om then h
    else by
      have hpos : 0 < xi * (D - 4 * Om * Om) := Int.mul_pos hxi (by omega)
      rw [Int.mul_sub] at hpos
      omega
  have hsx : 0 < s * s + xi * xi := by
    have hs2 : 0 ≤ s * s := int_sq_nonneg s
    have hx2 : 0 < xi * xi := Int.mul_pos hxi hxi
    omega
  have h2 : D * (s * s + xi * xi) ≤ 4 * Om * Om * (s * s + xi * xi) := by
    have hdiff : (4 * Om * Om - D) * (s * s + xi * xi)
        = 4 * Om * Om * (s * s + xi * xi) - D * (s * s + xi * xi) :=
      Int.sub_mul (4 * Om * Om) D (s * s + xi * xi)
    have hnn : 0 ≤ (4 * Om * Om - D) * (s * s + xi * xi) := Int.mul_nonneg (by omega) (by omega)
    omega
  have h3 : D * (s * s + xi * xi) - D * D = D * (2 * (xi * xi) + 2 * mu * xi) := by
    rw [← Int.mul_sub]
    congr 1
    dsimp only [D]
    omega
  have h4 : 0 < D * (2 * (xi * xi) + 2 * mu * xi) := by
    have hx2 : 0 < 2 * (xi * xi) := Int.mul_pos (by omega) (Int.mul_pos hxi hxi)
    have hmx : 0 ≤ 2 * mu * xi := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_pos hDpos (by omega)
  have hfinal : 0 < 4 * Om * Om * (s * s + xi * xi) - D * D := by omega
  exact hfinal
