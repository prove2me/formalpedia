-- Prove2me | solution 1 for UpperTheory.Gal.NearKilling.IneRel.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:56:15.395573+00:00
-- url     : https://prove2.me/submissions/5e730d31-a8a8-4203-b2cf-c069b1144729

import Definitions.hex_28.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_LimitEig
import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Definitions.hex_2f.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransferAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong
open UpperTheory UpperTheory.Gal UpperTheory.Gal.NearKilling
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.Gal.NearKilling
namespace IneRel
theorem _root_.solution (x : WD h) : IneRel x x := ⟨fun _ => rfl, fun _ k => k⟩
end IneRel
end UpperTheory.Gal.NearKilling
