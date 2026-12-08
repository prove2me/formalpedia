-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Geo.withBot_eq_of_add_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:16:36.158413+00:00
-- url     : https://prove2.me/submissions/1cd311a0-94f6-4ace-a3fd-c459456ef25b

import Definitions.hex_19.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPC
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_a8.hex_f2.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExtCContract
import Definitions.hex_83.hex_0b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_GenSmooth
import Definitions.hex_f2.hex_f4.Def_Lemmata_GeneralBFactThirdLast_Imports
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.AnForm.R
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
theorem solution {a : WithBot ℕ∞} {n : ℕ}
    (h : a + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) : a = (n : WithBot ℕ∞) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold WithBot; first | rfl | simp_all | ring | omega | grind | aesop)
