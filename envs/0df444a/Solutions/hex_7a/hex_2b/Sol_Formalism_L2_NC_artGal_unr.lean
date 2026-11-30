-- Prove2me | solution 1 for Formalism.L2.NC.artGal_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:11:09.125803+00:00
-- url     : https://prove2.me/submissions/89b63f9c-adf1-44d1-acd5-1127f62f0065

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
theorem _root_.solution (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : UnrOut (artGal c l Q) Q := by
  intro v hv A hA σ hσ
  show (QuotientGroup.mk σ : RCGGal c l Q) = 1
  rw [QuotientGroup.eq_one_iff]
  exact mem_rcgKer.2 fun _ _ φ hφ => hφ.2.2.2.2 v hv A hA σ hσ
end Formalism.L2.NC
