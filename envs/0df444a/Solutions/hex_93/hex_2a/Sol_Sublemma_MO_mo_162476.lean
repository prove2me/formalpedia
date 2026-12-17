-- Prove2me | solution 1 for Sublemma.MO.mo_162476
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:40:11.007511+00:00
-- url     : https://prove2.me/submissions/b80396c9-d6f1-4c10-86f2-e8d94b257585

import Mathlib
import Definitions.hex_34.hex_dd.Def_Sublemma_Rem_mo_162476

set_option autoImplicit false

open Problem

theorem solution :
    Function.Injective lineSum ∧ Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11 := by
  constructor <;> decide +kernel
