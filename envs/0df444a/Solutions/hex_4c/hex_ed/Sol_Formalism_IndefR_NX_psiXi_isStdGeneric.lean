-- Prove2me | solution 1 for Formalism.IndefR.NX.psiXi_isStdGeneric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:16:11.68623+00:00
-- url     : https://prove2.me/submissions/8c3bea0f-09f1-4055-9e43-11a207d11d38

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Theorems.hex_b3.hex_00.Thm_Formalism_IndefR_NX_comp_mulC_ne_one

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
variable {ι : Type} [Fintype ι] (p : ι → ℕ) (r : ℕ)
variable {p r}
namespace Formalism.IndefR.NX
theorem _root_.solution {K : Type} [Field K] (hp : ∀ x, (p x).Prime) (ξ : ∀ x, ZMod (p x))
    (θ : ∀ x, Multiplicative (ZMod (p x)) →* Kˣ) (hξ : 2 ≤ r → ∀ x, ξ x ≠ 0) (hθ : 2 ≤ r → ∀ x, θ x ≠ 1) :
    IsStdGeneric p r (psiXi p r ξ θ) := by
  refine ⟨thXi p ξ θ, fun hr x => ?_, fun u => rfl⟩
  haveI := Fact.mk (hp x)
  exact comp_mulC_ne_one (θ x) (hθ hr x) (hξ hr x)
end Formalism.IndefR.NX
