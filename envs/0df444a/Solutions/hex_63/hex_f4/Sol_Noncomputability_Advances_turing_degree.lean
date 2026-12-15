-- Prove2me | solution 1 for Noncomputability.Advances.turing_degree
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:15:30.834679+00:00
-- url     : https://prove2.me/submissions/ab05e4fe-aecb-4586-aa31-3416908f340d

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Theorems.hex_fb.hex_ad.Thm_Noncomputability_Advances_turing_degree_from_constructions
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction
import Theorems.hex_b6.hex_63.Thm_Noncomputability_sharing_construction



open Noncomputability Noncomputability.Advances

theorem solution (δ ε : ℚ) (hd : 0 < δ) (he : 0 < ε) :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf ∧
    EstimatesDecideHalting Channel.Q (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.P (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.C (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.hInf AllChannels ε :=
  Noncomputability.Advances.turing_degree_from_constructions hard_tests entropy_construction sharing_construction δ ε hd he
