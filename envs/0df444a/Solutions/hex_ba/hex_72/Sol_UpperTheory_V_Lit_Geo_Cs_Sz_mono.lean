-- Prove2me | solution 1 for UpperTheory.V.Lit.Geo.Cs.Sz.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:10:55.556604+00:00
-- url     : https://prove2.me/submissions/697c0815-b614-4666-a4e8-d91d44c68c87

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_CsDefs
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open scoped TensorProduct ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Geo.Cs
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace UpperTheory.V.Lit.Geo.Cs
namespace Sz
theorem _root_.solution {k : ℕ} {f : V → F} {p : V} {b c : ℝ} (h : Sz k f p b) (hb : b ≤ c) : Sz k f p c :=
  fun i hi => (h i hi).trans hb
end Sz
end UpperTheory.V.Lit.Geo.Cs
