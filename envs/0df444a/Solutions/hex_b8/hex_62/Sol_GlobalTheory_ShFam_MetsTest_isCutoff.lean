-- Prove2me | solution 1 for GlobalTheory.ShFam.MetsTest.isCutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:37.775005+00:00
-- url     : https://prove2.me/submissions/9bb106b4-48f8-4abf-ada8-5ddda615880a

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
import Theorems.hex_c5.hex_29.Thm_GlobalTheory_ShFam_contDiff_cutoff
import Theorems.hex_25.hex_b4.Thm_GlobalTheory_ShFam_cutoff_of_ge
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TrueGeo
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetsTest
namespace GlobalTheory.ShFam.MetsTest
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.IsCutoff cutoff :=
  ⟨contDiff_cutoff.1.contDiffOn, fun y _ => cutoff_mem y, fun _ h => cutoff_of_le h.2, fun _ h => cutoff_of_ge h,
    contDiff_cutoff.2.contDiffOn⟩
end GlobalTheory.ShFam.MetsTest
