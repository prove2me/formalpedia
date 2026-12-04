-- Prove2me | solution 1 for GlobalTheory.exists_cut_structureModule_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:15:49.60215+00:00
-- url     : https://prove2.me/submissions/fc803d5a-9194-49d3-a5bd-73683f8c1c1d

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_02.hex_c7.Thm_P2M_GlobalTheory_surjective_and_ker_unitToPush_subscheme__72f50cff12e4
import Theorems.hex_88.hex_55.Thm_GlobalTheory_IsMulBy_exists_cokernel_iso
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_isMulBy_cutHom
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist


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
theorem _root_.solution :
    ∃ e : cut (structureModule X) hL s ≅ (Scheme.Modules.pushforward
        (secIdeal hL s).subschemeι).obj (structureModule (secIdeal hL s).subscheme),
      cutπ _ hL s ≫ e.hom = unitToPush (secIdeal hL s).subschemeι :=
  have := isQuasicoherent_twist (F := structureModule X) (isLB_lbZPow hL (-1))
  (isMulBy_cutHom _ hL s).exists_cokernel_iso hL _ (surjective_and_ker_unitToPush_subschemeι _)
end GlobalTheory
