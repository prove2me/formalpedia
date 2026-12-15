-- Prove2me | solution 1 for Noncomputability.Advances.threshold_degree
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:16:27.306317+00:00
-- url     : https://prove2.me/submissions/20845c4f-17ef-4c19-b582-ef8f32d3fb29

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Theorems.hex_9a.hex_bd.Thm_Noncomputability_Advances_threshold_degree_from_constructions
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction
import Theorems.hex_b6.hex_63.Thm_Noncomputability_sharing_construction



open Noncomputability Noncomputability.Advances

theorem solution (δ : ℚ) (hd : 0 < δ) :
    CutDegree (fun T r => r < T.Q) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.P) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.C) (CloseRates δ) ∧
    CutDegree (fun T r => T.hInf < r) AllChannels :=
  Noncomputability.Advances.threshold_degree_from_constructions hard_tests entropy_construction sharing_construction δ hd
