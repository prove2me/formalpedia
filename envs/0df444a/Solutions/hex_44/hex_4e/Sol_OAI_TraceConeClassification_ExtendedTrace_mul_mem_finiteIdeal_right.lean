-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteIdeal_right
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:33:41.735498+00:00
-- url     : https://prove2.me/submissions/74818c10-7f0b-440f-9d6c-a59223dcf4fa

import Definitions.hex_d0.hex_c8.Def_TraceIdealTransportFiniteIdeal
import Theorems.hex_d8.hex_97.Thm_OAI_TraceConeClassification_ExtendedTrace_mul_mem_finiteIdeal_left

set_option autoImplicit false

open Filter Topology
open scoped NNReal ENNReal
open OAI OAI.TraceConeClassification OAI.TraceConeClassification.ExtendedTrace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem solution (τ : ExtendedTrace A) {x : A} (hx : x ∈ τ.finiteIdeal) (y : A) :
    x * y ∈ τ.finiteIdeal := by
  simpa only [star_mul, star_star] using
    star_mem (τ.mul_mem_finiteIdeal_left (star y) (star_mem hx))
