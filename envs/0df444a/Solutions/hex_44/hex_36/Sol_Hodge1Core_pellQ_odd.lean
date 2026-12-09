-- Prove2me | solution 1 for Hodge1Core.pellQ_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:22:08.63797+00:00
-- url     : https://prove2.me/submissions/f154a908-789b-4bec-be99-1a8d42cdaa1a

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB
import Theorems.hex_c9.hex_27.Thm_Hodge1Core_pellQ_mono_odd_pair

open Hodge1Core

theorem solution (k : Nat) : pellQ k % 2 = 1 :=
  (pellQ_mono_odd_pair k).2.1
