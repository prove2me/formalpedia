-- Prove2me | solution 1 for Auto.aux_betterInduction.recursive_constant_le_better
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:45:03.871387+00:00
-- url     : https://prove2.me/submissions/197045de-3978-4276-9ecb-dcc778fa816c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_fc.hex_77.Thm_Auto_aux_betterInduction_base_zero_bound
public import Theorems.hex_4c.hex_f0.Thm_Auto_aux_betterInduction_base_one_bound
public import Theorems.hex_73.hex_cb.Thm_Auto_aux_betterInduction_recursive_step_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_betterInduction
namespace Auto.aux_betterInduction
theorem _root_.solution (n : ℕ) :
    ∀ r : ℕ, r ≤ n →
      C_inductPositiveTermsByInduction n r ≤ C_betterInduction (n - r) := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero =>
      intro hr
      simpa [C_inductPositiveTermsByInduction] using base_zero_bound n
  | one =>
      intro hr
      have hbase := base_one_bound (n - 1)
      convert hbase using 1
      all_goals
        simp [C_inductPositiveTermsByInduction]
        norm_cast
        omega
  | more r ih0 ih1 =>
      intro hr
      have hrprev : r + 1 ≤ n := by omega
      have hprev := ih1 hrprev
      have hshift : n - (r + 1) = (n - (r + 2)) + 1 := by omega
      have hprev' :
          C_inductPositiveTermsByInduction n (r + 1) ≤
            C_betterInduction ((n - (r + 2)) + 1) := by
        simpa [hshift] using hprev
      have hstep := recursive_step_bound (n - (r + 2)) hprev'
      simpa [C_inductPositiveTermsByInduction] using hstep
end Auto.aux_betterInduction
