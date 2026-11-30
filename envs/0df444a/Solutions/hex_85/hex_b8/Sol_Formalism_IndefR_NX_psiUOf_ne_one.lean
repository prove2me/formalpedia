-- Prove2me | solution 1 for Formalism.IndefR.NX.psiUOf_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:13:56.06515+00:00
-- url     : https://prove2.me/submissions/8c1c6fd1-6b6e-4d28-878c-c20ae6a1733c

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Theorems.hex_39.hex_3a.Thm_Formalism_IndefR_NX_psiXi_ne_one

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
theorem _root_.solution (N : NData R H what₂) {K : Type} [Field K]
    (ξ : ∀ kv : (Σ k : Fin 2, N.PlG k), ZMod (H.g kv.1)) (θ : ∀ k : Fin 2, Multiplicative (ZMod (H.g k)) →* Kˣ)
    (hr : 2 ≤ R.r) (k : Fin 2) (v : N.PlG k) (hξ : ξ ⟨k, v⟩ ≠ 0) (hθ : θ k ≠ 1) : psiUOf N ξ θ ≠ 1 := by
  classical
  exact psiXi_ne_one ξ (fun kv => θ kv.1) hr ⟨k, v⟩ (H.g_prime k) hξ hθ
end Formalism.IndefR.NX
