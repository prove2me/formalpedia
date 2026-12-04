-- Prove2me | solution 1 for PositivityTheory.RgJS.RigidityLemmas.unrAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:51:59.109476+00:00
-- url     : https://prove2.me/submissions/82a2fb1f-44f4-4d80-9b69-11e4943bbb2a

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_cf.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_RigidityCriterion_JacquetShalikaRigidityOfBound
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RigidityLemmas
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]
namespace PositivityTheory.RgJS.RigidityLemmas
theorem _root_.solution {χ : HChar E} {w : HeightOneSpectrum (𝓞 E)} (h : χ.UnrAt w) : (χ⁻¹).UnrAt w := fun x hx => by
  show (χ⁻¹).loc w x = 1
  rw [HChar.loc_inv, h x hx, inv_one]
end PositivityTheory.RgJS.RigidityLemmas
