-- Prove2me | solution 1 for Formalism.L2.NC.artGal_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:21:23.649801+00:00
-- url     : https://prove2.me/submissions/a6a61ed9-cfbd-482f-a03e-5a55f423f735

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace Formalism.L2.NC
theorem _root_.solution (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : AntiHom c (artGal c l Q) := by
  intro g g' h
  show (QuotientGroup.mk g' : RCGGal c l Q) = (QuotientGroup.mk g)⁻¹
  rw [← QuotientGroup.mk_inv, QuotientGroup.eq]
  refine mem_rcgKer.2 fun A _ φ hφ => ?_
  rw [map_mul, map_inv, map_inv, hφ.2.2.2.1 g g' h, inv_inv, mul_inv_cancel]
end Formalism.L2.NC
