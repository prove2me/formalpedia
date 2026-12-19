-- Prove2me | solution 1 for GlobalTheory.TorRef.phiDivO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T17:56:02.94687+00:00
-- url     : https://prove2.me/submissions/3fabbb41-0012-4a7c-b395-2c06f7f5d0bd

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnConesStatement
import Definitions.hex_3d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasisStatement
import Definitions.hex_d3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormRealCombinationStatement
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegersStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorOrderHolds
import Theorems.hex_35.hex_06.Thm_GlobalTheory_TorRef_PhiDivO_cone
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c3.hex_c7.Thm_GlobalTheory_T_linear_forms_on_cones
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : PhiDivOSt := by
  intro E _ _ _ H D l Xo c Z g φs 𝒩 φ hg hs hR hZ a d b
  exact GlobalTheory.T.linear_forms_on_cones E H D l Xo c Z (ConeO H φ) _
    (fun X _ _ _ _ hX m γ hγ => GlobalTheory.TorRef.PhiDivO.cone hg hs hR a d b X hX m γ hγ) hZ
end GlobalTheory.TorRef
