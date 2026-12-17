-- Prove2me | solution 1 for GlobalTheory.Mean4O.HtTieRead.isClosed_basePt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:35:06.318856+00:00
-- url     : https://prove2.me/submissions/c20d465c-fbf5-4de4-8853-eec2b7a3d6d3

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_7c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricFinitelyManyPlacesStatement
import Definitions.hex_07.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlacesStatement
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPointStatement
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraicStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAverageOverLiftsStatement
import Definitions.hex_7b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChangeStatement
import Definitions.hex_ed.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedBasePt
import Theorems.hex_d4.hex_7f.Thm_GlobalTheory_Mean4O_liesUnder_basePt
import Theorems.hex_bc.hex_89.Thm_GlobalTheory_T_closed_point_below_algebraic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
namespace HtTieRead
theorem _root_.solution {D : D7} (O : Setup D) (y : Pt O.s) : IsClosed ({basePt O.Φ y} : Set (O.var (compPt O.s y)).X) := by
  obtain ⟨p, -, -, e⟩ := liesUnder_basePt O.Φ y
  rw [← e]
  exact GlobalTheory.T.closed_point_below_algebraic _ _ p
end HtTieRead
end GlobalTheory.Mean4O
