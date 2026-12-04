-- Prove2me | solution 1 for GlobalTheory.VB.IsProjCurve.deg_le_of_genRank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:55:59.211009+00:00
-- url     : https://prove2.me/submissions/13195fb4-e555-42b1-aeb2-3ed2906a3460

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_f6.hex_0a.Thm_GlobalTheory_VB_genRank_cokernel
import Theorems.hex_77.hex_98.Thm_GlobalTheory_VB_IsProjCurve_isProperCurve
import Theorems.hex_50.hex_38.Thm_GlobalTheory_VB_IsProperCurve_deg_eq_hdim
import Theorems.hex_7f.hex_6a.Thm_GlobalTheory_VB_IsProjCurve_deg_cokernel
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover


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
theorem _root_.solution (i : G ⟶ F) [Mono i] [IsFiniteQC G] [IsFiniteQC F]
    (h : genRank G = genRank F) : deg k G ≤ deg k F := by
  have h0 := genRank_cokernel i
  have h1 := hC.isProperCurve.deg_eq_hdim (F := cokernel i) (by omega)
  rw [hC.deg_cokernel] at h1
  omega
end GlobalTheory.VB.IsProjCurve
