-- Prove2me | solution 1 for UpperTheory.GalS.away_nice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:58:41.059169+00:00
-- url     : https://prove2.me/submissions/15ba3e67-70f0-482a-bab5-b5c5f74aa21a

import Definitions.hex_90.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConjBis
import Definitions.hex_95.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_PowEqOneOfRoots
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Definitions.hex_bf.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CuspOfPair
import Definitions.hex_b4.hex_6c.Def_Development_AutomorphicArithmetic_NaturalDivisibility_ExistsContinuousRingEquivPadicOfTotallySplit
import Definitions.hex_fb.hex_77.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_OfStar
import Theorems.hex_13.hex_23.Thm_UpperTheory_GalS_star_guard
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open UpperTheory.GalStar
open scoped commutatorElement
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalS
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.GalS
theorem _root_.solution {x y : WD h} (a : AwayB x y) (k : NcW y) :
    x.mono0 ∧ ∀ g : ↥(Weil h), deg g = 0 → x.charPol g = y.charPol g := by
  rcases star_guard k with ⟨q, t, s⟩ | t
  · exact a.tame0 q t s k.2.1
  · rw [a.tor t k.2.1]; exact ⟨k.2.1, fun _ _ => rfl⟩
end UpperTheory.GalS
