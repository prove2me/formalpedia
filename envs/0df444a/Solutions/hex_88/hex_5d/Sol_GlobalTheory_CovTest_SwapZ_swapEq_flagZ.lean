-- Prove2me | solution 1 for GlobalTheory.CovTest.SwapZ.swapEq_flagZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:03.44884+00:00
-- url     : https://prove2.me/submissions/329b4091-d3da-48f1-9375-a9a608e1ccdb

import Mathlib
import Definitions.hex_68.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombEquiv
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGradedLinesIsometricStatement
import Definitions.hex_99.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreeEqFlagDegreeStatement
import Definitions.hex_ae.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapFlagDegreeIdentity
import Theorems.hex_57.hex_96.Thm_GlobalTheory_CovTest_SwapZ_swap_of_model
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_da.hex_ee.Thm_GlobalTheory_T_flag_variety_graded_lines_isometric
import Theorems.hex_86.hex_42.Thm_GlobalTheory_T_generic_degree_eq_flag_degree
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.SwapZ
namespace GlobalTheory.CovTest.SwapZ
theorem _root_.solution : Hypotheses2 → GlobalTheory.Published.ArDegree → ∀ G, Homog G → SwapFl G → ∀ (D : D7) (Y : DV.ShimX D.what₂.Tau) (hh : Fn Y), GlobalTheory.FlagZ.IsHh D.what₂.Tau Y.N hh → SwapEq Y G hh (degFl D.what₂.Tau Y.N) :=
  fun hP hA G _ hG D Y hh H => swap_of_model GlobalTheory.T.flag_variety_graded_lines_isometric (GlobalTheory.T.generic_degree_eq_flag_degree hP hA) G hG D Y hh H
end GlobalTheory.CovTest.SwapZ
