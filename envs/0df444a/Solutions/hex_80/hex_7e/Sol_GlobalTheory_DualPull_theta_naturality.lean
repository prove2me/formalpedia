-- Prove2me | solution 1 for GlobalTheory.DualPull.theta_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:36:04.50048+00:00
-- url     : https://prove2.me/submissions/27f00b7f-2eed-4da6-97eb-8d1bcfb5891a

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Theorems.hex_e3.hex_de.Thm_GlobalTheory_DualPull_dualApp_theta
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
set_option autoImplicit false
noncomputable section
open GlobalTheory.LB (resG_resG resG_self homOfLinear)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.DualPull
variable {X Y : Scheme.{0}}
variable {P : Y.Modules} {T : Y.Opens}
variable (f : Y ⟶ X)
variable {F G : X.Modules} {V : X.Opens}
namespace GlobalTheory.DualPull
theorem _root_.solution (φ : F ⟶ G) :
    (Scheme.Modules.pullback f).map (dualMap φ) ≫ theta f F =
      theta f G ≫ dualMap ((Scheme.Modules.pullback f).map φ) :=
  pull_ext f fun V l => dual_pull_ext f le_rfl fun W h S hS e s => by
    change dualApp ((theta f F).app _ (((Scheme.Modules.pullback f).map (dualMap φ)).app _ _)) hS _ =
      dualApp ((theta f G).app _ _) hS (((Scheme.Modules.pullback f).map φ).app _ _)
    rw [QCoh.pullback_map_app_pullbackSections, QCoh.pullback_map_app_pullbackSections,
      dualApp_theta f _ h, dualApp_theta f _ h, dualApp_dualMap]
end GlobalTheory.DualPull
