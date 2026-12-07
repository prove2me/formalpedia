-- Prove2me | solution 2 for JardenShami.mem_histFun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:12.249348+00:00
-- url     : https://prove2.me/submissions/70a2ad2a-7f04-4ebd-a274-58f5ecbfb675

import Definitions.hex_a3.hex_63.Def_MyResearchesLLMLean_JardenShami_Section3
import Mathlib.Data.Sym.Sym2.Order
import Definitions.hex_ac.hex_b2.Def_MyResearchesLLMLean_JardenShami_Section4
set_option autoImplicit true
open Cardinal
universe u v w
noncomputable section
open JardenShami
open Tree
variable {T : Type w} [PartialOrder T] [IsTree T]
theorem solution {s p : T} {α : Ordinal.{w}} : (α, p) ∈ histFun s ↔ p < s ∧ ht p = α := by 
  exact Iff.rfl
