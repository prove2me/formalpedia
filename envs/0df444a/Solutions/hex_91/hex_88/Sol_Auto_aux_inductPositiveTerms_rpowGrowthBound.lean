-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.rpowGrowthBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:37.70195+00:00
-- url     : https://prove2.me/submissions/d45e47a4-4668-4fb0-98f2-d3fa3fd98a40

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution (A D h q a : ℝ)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    (A * (D + h + q)) ^ a ≤
      A ^ (2 : ℕ) * D ^ a * (1 + h) ^ (2 : ℕ) * (1 + q) ^ (2 : ℕ) := by
  have hDh : h ≤ D * h := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) hh]
  have hDq : q ≤ D * q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) hq]
  have hDhq : 0 ≤ D * h * q := by positivity
  have hsum : D + h + q ≤ D * (1 + h) * (1 + q) := by
    calc
      D + h + q ≤ D + D * h + D * q + D * h * q := by linarith
      _ = D * (1 + h) * (1 + q) := by ring
  have hbase :
      (A * (D + h + q)) ^ a ≤ (A * (D * (1 + h) * (1 + q))) ^ a := by
    apply Real.rpow_le_rpow
    · positivity
    · exact mul_le_mul_of_nonneg_left hsum (by linarith)
    · exact ha0
  have hfactor :
      (A * (D * (1 + h) * (1 + q))) ^ a =
        A ^ a * D ^ a * (1 + h) ^ a * (1 + q) ^ a := by
    rw [Real.mul_rpow (by linarith) (by positivity),
      Real.mul_rpow (by linarith) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hApow : A ^ a ≤ A ^ (2 : ℕ) := by
    simpa only [Real.rpow_two] using
      (Real.rpow_le_rpow_of_exponent_le hA ha2)
  have hhpow : (1 + h) ^ a ≤ (1 + h) ^ (2 : ℕ) := by
    simpa only [Real.rpow_two] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ha2)
  have hqpow : (1 + q) ^ a ≤ (1 + q) ^ (2 : ℕ) := by
    simpa only [Real.rpow_two] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ha2)
  calc
    (A * (D + h + q)) ^ a ≤ (A * (D * (1 + h) * (1 + q))) ^ a := hbase
    _ = A ^ a * D ^ a * (1 + h) ^ a * (1 + q) ^ a := hfactor
    _ ≤ A ^ (2 : ℕ) * D ^ a * (1 + h) ^ (2 : ℕ) * (1 + q) ^ (2 : ℕ) := by
      gcongr
end Auto.aux_inductPositiveTerms
