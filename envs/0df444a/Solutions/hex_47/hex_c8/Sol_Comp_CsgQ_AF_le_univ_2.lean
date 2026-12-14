-- Prove2me | solution 2 for Comp.CsgQ.AF_le_univ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:25.830015+00:00
-- url     : https://prove2.me/submissions/d9fc0817-b040-4986-89ed-b8760f5eb0ca

import Mathlib
import Definitions.hex_88.hex_41.Def_Comp_QualitativeLimitFinset
import Definitions.hex_b8.hex_95.Def_Comp_QualitativeAlmostFinset
set_option autoImplicit true
open Comp
open Csg
open Comp.CsgQ
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq S] [DecidableEq A1] [DecidableEq A2]
theorem solution (G : CsgQ S A1 A2) (h : G.WellFormed) (b : Finset S) :
    (G.toCSG h).AF ↑b ≤ (↑(Finset.univ : Finset S) : Set S) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
