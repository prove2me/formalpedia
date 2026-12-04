-- Prove2me | solution 1 for GlobalTheory.VB.IsProjCurve.deg_le_deg_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:34.444854+00:00
-- url     : https://prove2.me/submissions/7bd77a98-9d3a-4006-b9b6-e43b2fffc205

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_ff.hex_cf.Thm_GlobalTheory_VB_genRank_sat
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_60.hex_3d.Thm_GlobalTheory_VB_IsProjCurve_deg_le_of_genRank_eq
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {r s : ℕ}
variable (k : Type) [Field k] [Algebra k Γ(X, ⊤)]
variable [IsIntegral X]
variable {k}
open GlobalTheory.VB.IsProjCurve
variable (hC : IsProjCurve k X)
include hC
namespace GlobalTheory.VB.IsProjCurve
theorem _root_.solution (i : G ⟶ F) [Mono i] [IsFiniteQC G] [IsFiniteQC F] :
    deg k G ≤ deg k (sat i) :=
  have := hC.isNoetherian
  hC.deg_le_of_genRank_eq (toSat i) (genRank_sat i).symm
end GlobalTheory.VB.IsProjCurve
