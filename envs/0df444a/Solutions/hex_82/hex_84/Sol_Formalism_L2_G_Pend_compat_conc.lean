-- Prove2me | solution 1 for Formalism.L2.G.Pend.compat_conc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:52:20.076794+00:00
-- url     : https://prove2.me/submissions/8ab2bdfa-8ce7-4b27-ab53-9dc06f1b78d5

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
import Theorems.hex_05.hex_41.Thm_Formalism_L2_G_Pend_rdW_frob_iter
import Theorems.hex_23.hex_8b.Thm_Formalism_L2_G_Pend_iota_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_7c.Thm_Formalism_L2_G_gL_jO
import Theorems.hex_45.hex_6c.Thm_Formalism_L2_G_iC_alg
import Theorems.hex_bc.hex_69.Thm_Formalism_L2_G_sig_pow_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L]
namespace Formalism.L2.G.Pend
theorem _root_.solution (s : ℕ) (x : WQ p n) :
    embLC (k0ToC p) L (algebraMap (KO p n) L (iota p n ((sig p n ^ s) (algebraMap (WQ p n) (QQ p n) x)))) =
      k0ToC p (algebraMap (WW p) (K0 p) ((sigW p)^[s] (rdW p n x))) := by
  rw [sig_pow_alg, iota_alg, ← IsScalarTower.algebraMap_apply (OO p n) (KO p n) L, ← rdW_frob_iter]
  show iC (k0ToC p) (gL L _) = _
  rw [gL_jO, iC_alg]
  rfl
end Formalism.L2.G.Pend
