-- Prove2me | solution 1 for Auto.aux_inductPositiveTermsByInduction.distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:48:01.114272+00:00
-- url     : https://prove2.me/submissions/fc9f7bc5-1ff5-4a62-9c69-76127a0039df

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_23.hex_f8.Thm_Auto_vanishingKernelIntegral
public import Theorems.hex_0d.hex_8e.Thm_Auto_inductPositiveTerms_implies_increaseData
public import Theorems.hex_01.hex_c7.Thm_Auto_vanishingDiagonal_implies_inductPositiveTerms
public import Theorems.hex_76.hex_1d.Thm_Auto_diagonalBand_implies_vanishingDiagonal
public import Theorems.hex_f5.hex_e2.Thm_Auto_increaseData_implies_diagonalBand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTermsByInduction
namespace Auto.aux_inductPositiveTermsByInduction
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    ∀ r : ℕ, ∀ _hr : r < n,
      InductPositiveTerms n (n - r) (C_inductPositiveTermsByInduction n r)
        (by omega) (by omega)
        (aux_one_le_C_inductPositiveTermsByInduction n r) := by
  intro r
  induction r with
  | zero =>
      intro hr
      have hterminal : VanishingDiagonal n n 1 hn le_rfl (by norm_num) :=
        (vanishingKernelIntegral n hn).2
      have hipt := vanishingDiagonal_implies_inductPositiveTerms
        (n := n) (k := n) (C := 1) hn le_rfl (by norm_num) hterminal
      convert hipt using 1
      all_goals
        simp [C_inductPositiveTermsByInduction,
          C_vanishingDiagonalImpliesInductPositiveTerms] <;> ring
  | succ r ih =>
      intro hr
      have hr' : r < n := by omega
      have hprev := ih hr'
      cases r with
      | zero =>
          have hk : 1 ≤ n - 1 := by omega
          have hkn : n - 1 ≤ n - 1 := le_rfl
          have hCprev : 1 ≤ C_inductPositiveTermsByInduction n 0 :=
            aux_one_le_C_inductPositiveTermsByInduction n 0
          have hprev' :
              InductPositiveTerms n ((n - 1) + 1)
                (C_inductPositiveTermsByInduction n 0)
                (by omega) (by omega) hCprev := by
            convert hprev using 1; omega
          have hincrease := inductPositiveTerms_implies_increaseData
            (n := n) (k := n - 1)
            (C := C_inductPositiveTermsByInduction n 0) hk hkn hCprev hprev'
          have hCincrease :
              1 ≤ C_inductPositiveTermsByInduction n 0 *
                C_inductPositiveTermsImplyIncreaseData :=
            one_le_mul_of_one_le_of_one_le hCprev
              aux_one_le_C_inductPositiveTermsImplyIncreaseData
          have hband := increaseData_implies_diagonalBand
            (n := n) (k := n - 1)
            (C := C_inductPositiveTermsByInduction n 0 *
              C_inductPositiveTermsImplyIncreaseData)
            hk hkn hCincrease hincrease
          have hvanishing := diagonalBand_implies_vanishingDiagonal
            (n := n) (k := n - 1)
            (C := C_increaseDataImpliesDiagonalBand (n - 1) n
              (C_inductPositiveTermsByInduction n 0 *
                C_inductPositiveTermsImplyIncreaseData))
            hk hkn
            (aux_one_le_C_increaseDataImpliesDiagonalBand (n - 1) n hCincrease)
            hband
          have hipt := vanishingDiagonal_implies_inductPositiveTerms
            (n := n) (k := n - 1)
            (C := C_increaseDataImpliesDiagonalBand (n - 1) n
              (C_inductPositiveTermsByInduction n 0 *
                C_inductPositiveTermsImplyIncreaseData))
            hk (by omega)
            (aux_one_le_C_increaseDataImpliesDiagonalBand (n - 1) n hCincrease)
            hvanishing
          convert hipt using 1
          all_goals
            simp [C_inductPositiveTermsByInduction,
              C_vanishingDiagonalImpliesInductPositiveTerms,
              C_increaseDataImpliesDiagonalBand]; ring
      | succ q =>
          have hk : 1 ≤ n - (q + 2) := by omega
          have hkn : n - (q + 2) ≤ n - 1 := by omega
          have hinterior : n - (q + 2) < n - 1 := by omega
          have hCprev : 1 ≤ C_inductPositiveTermsByInduction n (q + 1) :=
            aux_one_le_C_inductPositiveTermsByInduction n (q + 1)
          have hprev' :
              InductPositiveTerms n ((n - (q + 2)) + 1)
                (C_inductPositiveTermsByInduction n (q + 1))
                (by omega) (by omega) hCprev := by
            convert hprev using 1; omega
          have hincrease := inductPositiveTerms_implies_increaseData
            (n := n) (k := n - (q + 2))
            (C := C_inductPositiveTermsByInduction n (q + 1))
            hk hkn hCprev hprev'
          have hCincrease :
              1 ≤ C_inductPositiveTermsByInduction n (q + 1) *
                C_inductPositiveTermsImplyIncreaseData :=
            one_le_mul_of_one_le_of_one_le hCprev
              aux_one_le_C_inductPositiveTermsImplyIncreaseData
          have hband := increaseData_implies_diagonalBand
            (n := n) (k := n - (q + 2))
            (C := C_inductPositiveTermsByInduction n (q + 1) *
              C_inductPositiveTermsImplyIncreaseData)
            hk hkn hCincrease hincrease
          have hvanishing := diagonalBand_implies_vanishingDiagonal
            (n := n) (k := n - (q + 2))
            (C := C_increaseDataImpliesDiagonalBand (n - (q + 2)) n
              (C_inductPositiveTermsByInduction n (q + 1) *
                C_inductPositiveTermsImplyIncreaseData))
            hk hkn
            (aux_one_le_C_increaseDataImpliesDiagonalBand (n - (q + 2)) n hCincrease)
            hband
          have hipt := vanishingDiagonal_implies_inductPositiveTerms
            (n := n) (k := n - (q + 2))
            (C := C_increaseDataImpliesDiagonalBand (n - (q + 2)) n
              (C_inductPositiveTermsByInduction n (q + 1) *
                C_inductPositiveTermsImplyIncreaseData))
            hk (by omega)
            (aux_one_le_C_increaseDataImpliesDiagonalBand (n - (q + 2)) n hCincrease)
            hvanishing
          convert hipt using 1
          all_goals
            simp [C_inductPositiveTermsByInduction,
              C_vanishingDiagonalImpliesInductPositiveTerms,
              C_increaseDataImpliesDiagonalBand, hinterior]; ring_nf
end Auto.aux_inductPositiveTermsByInduction
