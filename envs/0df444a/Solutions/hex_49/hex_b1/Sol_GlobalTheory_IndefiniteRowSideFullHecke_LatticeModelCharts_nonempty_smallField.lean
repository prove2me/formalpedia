-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.nonempty_smallField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:00.505429+00:00
-- url     : https://prove2.me/submissions/6b4a5f1f-484d-4c1c-9c71-00f4d48bbaea

import Mathlib
import Definitions.hex_d5.hex_cf.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_AbelianAt
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4e.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LatticeModelCharts
import Theorems.hex_6d.hex_37.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeModelCharts_exists_smallField
import Theorems.hex_b9.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeModelCharts_mk_padicComplex_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.DIV.Cons NumberField
open scoped PowerSeries Cardinal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
theorem _root_.solution (p : ℕ) [Fact p.Prime] : Nonempty (SmallField p) :=
  (exists_smallField (Formalism.MainNotions.DIV.Inh.cfPadic p) (mk_padicComplex_le p)).nonempty
end GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts
