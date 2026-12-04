-- Prove2me | solution 1 for Formalism.L2.Col.rhoK_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:35:55.36328+00:00
-- url     : https://prove2.me/submissions/6e3a5683-6cf0-49d2-8dfb-fe922302fa40

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Theorems.hex_70.hex_9e.Thm_Formalism_L2_Col_brp_wsum
import Theorems.hex_82.hex_f4.Thm_Formalism_L2_Col_brp_trAct_scalar
import Theorems.hex_7d.hex_aa.Thm_Formalism_L2_Col_brp_detTwK_scalar
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : DomWeight n) (t : Kˣ) :
    rhoK (oneW lam) (fun _ => brpSc K t) = ((t : K) ^ wsum lam) • (1 : Module.End K (VV K (oneW lam))) := by
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  show actP (oneW lam) (fun _ => brpSc K t) F.1 = _
  rw [LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul, actP, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, brp_trAct_scalar K lam t F.1 F.2, brp_detTwK_scalar, smul_smul]
  congr 1
  rw [wsum, brp_wsum, zpow_add₀ (Units.ne_zero t), zpow_natCast]
  ring
end Formalism.L2.Col
