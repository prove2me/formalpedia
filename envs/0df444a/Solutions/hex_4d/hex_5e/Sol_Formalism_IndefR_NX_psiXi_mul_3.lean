-- Prove2me | solution 3 for Formalism.IndefR.NX.psiXi_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:47:57.842547+00:00
-- url     : https://prove2.me/submissions/fd55b15d-856a-4804-b46f-d37472ccbbc0

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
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
theorem solution {K : Type} [Field K] (ξ : ∀ x, ZMod (p x)) (θ : ∀ x, Multiplicative (ZMod (p x)) →* Kˣ)
    (u v : Uup p r) : psiXi p r ξ θ (u * v) = psiXi p r ξ θ u * psiXi p r ξ θ v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
