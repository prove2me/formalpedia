-- Prove2me | solution 1 for QStab.Sec9.CB2.certCells_0_1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-16T02:44:25.356934+00:00
-- url     : https://prove2.me/submissions/fda64b1a-65f4-400e-b862-3df5d59c22a8

import Definitions.hex_f9.hex_15.Def_QStab_Sec9_CB2_Engine

theorem cert_check_00 : QStab.Sec9.CB2.checkTraps 12 0 (QStab.Sec9.CB2.PP QStab.Sec9.CB2.ci0) [(-16, 16, 0, 0, .leaf), (0, 16, 0, 0, .leaf)] = true := by decide +kernel

theorem cert_check_01 : QStab.Sec9.CB2.checkTraps 13 12 (QStab.Sec9.CB2.J1P QStab.Sec9.CB2.ci0) [(-16, 2, 0, 2, .leaf), (-14, 8, 2, 4, .leaf), (-6, 12, 6, 0, .leaf), (6, 8, 6, -4, .leaf), (14, 2, 2, -2, .leaf)] = true := by decide +kernel

theorem cert_check_02 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-16) 2 0 (2) .leaf = true := by decide +kernel

theorem cert_check_03 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-14) 8 2 (4) (.su .leaf .leaf) = true := by decide +kernel

theorem cert_check_04 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-6) 12 6 (0) (.su .leaf .leaf) = true := by decide +kernel

theorem cert_check_05 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (6) 8 6 (-4) (.su .leaf .leaf) = true := by decide +kernel

theorem cert_check_06 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (14) 2 2 (-2) (.su (.su (.su .leaf (.su .leaf .leaf)) .leaf) .leaf) = true := by decide +kernel

theorem cert_check_07 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-16) 2 0 (2) (.su (.su .leaf .leaf) .leaf) = true := by decide +kernel

theorem cert_check_08 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-14) 8 2 (4) (.su (.su (.su .leaf .leaf) .leaf) .leaf) = true := by decide +kernel

theorem cert_check_09 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-6) 12 6 (0) (.su .leaf .leaf) = true := by decide +kernel

theorem cert_check_10 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (6) 8 6 (-4) .leaf = true := by decide +kernel

theorem cert_check_11 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (14) 2 2 (-2) .leaf = true := by decide +kernel

theorem cert_check_12 : QStab.Sec9.CB2.checkTraps 12 0 (QStab.Sec9.CB2.PP QStab.Sec9.CB2.ci1) [(-16, 16, 0, 0, .leaf), (0, 16, 0, 0, .leaf)] = true := by decide +kernel

theorem cert_check_13 : QStab.Sec9.CB2.checkTraps 13 12 (QStab.Sec9.CB2.J1P QStab.Sec9.CB2.ci1) [(-16, 2, 0, 2, .leaf), (-14, 8, 2, 4, .leaf), (-6, 12, 6, 0, .leaf), (6, 8, 6, -4, .leaf), (14, 2, 2, -2, .leaf)] = true := by decide +kernel

theorem cert_check_14 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-16) 2 0 (2) .leaf = true := by decide +kernel

theorem cert_check_15 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-14) 8 2 (4) .leaf = true := by decide +kernel

theorem cert_check_16 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-6) 12 6 (0) .leaf = true := by decide +kernel

theorem cert_check_17 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (6) 8 6 (-4) (.su .leaf .leaf) = true := by decide +kernel

theorem cert_check_18 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (14) 2 2 (-2) .leaf = true := by decide +kernel

theorem cert_check_19 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-16) 2 0 (2) (.su .leaf .leaf) = true := by decide +kernel

theorem cert_check_20 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-14) 8 2 (4) (.su (.su .leaf .leaf) .leaf) = true := by decide +kernel

theorem cert_check_21 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-6) 12 6 (0) .leaf = true := by decide +kernel

theorem cert_check_22 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (6) 8 6 (-4) .leaf = true := by decide +kernel

theorem cert_check_23 : QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (14) 2 2 (-2) .leaf = true := by decide +kernel

theorem solution :
    (QStab.Sec9.CB2.checkTraps 12 0 (QStab.Sec9.CB2.PP QStab.Sec9.CB2.ci0) [(-16, 16, 0, 0, .leaf), (0, 16, 0, 0, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkTraps 13 12 (QStab.Sec9.CB2.J1P QStab.Sec9.CB2.ci0) [(-16, 2, 0, 2, .leaf), (-14, 8, 2, 4, .leaf), (-6, 12, 6, 0, .leaf), (6, 8, 6, -4, .leaf), (14, 2, 2, -2, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-16) 2 0 (2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-14) 8 2 (4) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-6) 12 6 (0) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (6) 8 6 (-4) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (14) 2 2 (-2) (.su (.su (.su .leaf (.su .leaf .leaf)) .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-16) 2 0 (2) (.su (.su .leaf .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-14) 8 2 (4) (.su (.su (.su .leaf .leaf) .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-6) 12 6 (0) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (6) 8 6 (-4) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (14) 2 2 (-2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkTraps 12 0 (QStab.Sec9.CB2.PP QStab.Sec9.CB2.ci1) [(-16, 16, 0, 0, .leaf), (0, 16, 0, 0, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkTraps 13 12 (QStab.Sec9.CB2.J1P QStab.Sec9.CB2.ci1) [(-16, 2, 0, 2, .leaf), (-14, 8, 2, 4, .leaf), (-6, 12, 6, 0, .leaf), (6, 8, 6, -4, .leaf), (14, 2, 2, -2, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-16) 2 0 (2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-14) 8 2 (4) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-6) 12 6 (0) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (6) 8 6 (-4) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (14) 2 2 (-2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-16) 2 0 (2) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-14) 8 2 (4) (.su (.su .leaf .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-6) 12 6 (0) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (6) 8 6 (-4) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (14) 2 2 (-2) .leaf = true) :=
  ⟨cert_check_00, cert_check_01, cert_check_02, cert_check_03, cert_check_04, cert_check_05, cert_check_06, cert_check_07, cert_check_08, cert_check_09, cert_check_10, cert_check_11, cert_check_12, cert_check_13, cert_check_14, cert_check_15, cert_check_16, cert_check_17, cert_check_18, cert_check_19, cert_check_20, cert_check_21, cert_check_22, cert_check_23⟩
