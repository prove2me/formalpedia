-- Prove2me | solution 1 for LateralTheory.E.LeafProjModelPfImm.LeafProjModel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:41.951887+00:00
-- url     : https://prove2.me/submissions/f2faa0c7-13f6-47d3-a4c6-62e1be8fbc5e

import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_53.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPfImm
import Theorems.hex_46.hex_c0.Thm_LateralTheory_E_LeafProjModelPfImm_leafQProjImm
import Theorems.hex_c9.hex_fd.Thm_LateralTheory_E_LeafProjModelPf_LeafProjModel_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPfImm
namespace LateralTheory.E.LeafProjModelPfImm
theorem _root_.solution : LateralTheory.E.LeafCloseBCut.LeafProjModel :=
  LateralTheory.E.LeafProjModelPf.LeafProjModel_of leafQProjImm
end LateralTheory.E.LeafProjModelPfImm
