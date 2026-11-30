-- Prove2me | solution 1 for Formalism.IndefR.NX.NExpTied.xiRedNZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:05:58.627966+00:00
-- url     : https://prove2.me/submissions/a78e5b7a-21bd-445c-859e-9249ae2749b7

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Theorems.hex_0c.hex_26.Thm_Formalism_IndefR_NX_xi_ne_zero_of_isStdGeneric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace Formalism.IndefR.NX
namespace NExpTied
theorem _root_.solution {D : D7} (T : NExpTied D) (hr : 2 ≤ D.R.r) (i : D.ntw.Tw) : XiRedNZ D := by
  classical
  intro kv
  obtain ⟨θ, -, hψ⟩ := T.psiU_xi i true
  exact xi_ne_zero_of_isStdGeneric T.U_eq _ (T.psiU_gen i true) (xiRed D) (fun kv => θ kv.1)
    (fun u => (hψ u).trans rfl) hr (fun kv => ⟨(D.host.g_prime kv.1).ne_zero⟩) kv
end NExpTied
end Formalism.IndefR.NX
