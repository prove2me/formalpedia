-- Prove2me | solution 1 for P2M_GlobalTheory_ker_cut__app_b8c4c78cee0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:33:53.421395+00:00
-- url     : https://prove2.me/submissions/e6dd7d88-0aec-4e72-821e-e81ddfe39305

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_d2.hex_57.Thm_P2M_GlobalTheory_IsMulBy_ker___app_c44722991e52
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_isMulBy_cutHom
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} (F : X.Modules) (hL : L.IsLB) (s : L.Sec)
namespace GlobalTheory
theorem _root_.solution [F.IsQuasicoherent] (W : X.affineOpens) :
    LinearMap.ker (appLinear (cutπ F hL s) W.1) = (secIdeal hL s).ideal W • ⊤ :=
  (isMulBy_cutHom F hL s).ker_π_app hL W
end GlobalTheory
