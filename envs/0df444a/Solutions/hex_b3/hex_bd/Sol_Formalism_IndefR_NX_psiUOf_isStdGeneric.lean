-- Prove2me | solution 1 for Formalism.IndefR.NX.psiUOf_isStdGeneric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:34.715086+00:00
-- url     : https://prove2.me/submissions/9faaf5ad-f6a9-49a2-a69b-cedec0b8d9a6

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Theorems.hex_4c.hex_ed.Thm_Formalism_IndefR_NX_psiXi_isStdGeneric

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
    (hξ : 2 ≤ R.r → ∀ kv, ξ kv ≠ 0) (hθ : 2 ≤ R.r → ∀ k, θ k ≠ 1) :
    IsStdGeneric (fun kv : (Σ k : Fin 2, N.PlG k) => H.g kv.1) R.r (psiUOf N ξ θ) :=
  psiXi_isStdGeneric (fun kv : (Σ k : Fin 2, N.PlG k) => H.g_prime kv.1) ξ _ hξ
    (fun hr (kv : Σ k : Fin 2, N.PlG k) => hθ hr kv.1)
end Formalism.IndefR.NX
