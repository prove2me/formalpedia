-- Prove2me | solution 1 for UpperTheory.V.Ws.suppM_uQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:44.09512+00:00
-- url     : https://prove2.me/submissions/14e6ca2f-998f-4625-a858-2f4596a492fe

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {R : Type} [CommRing R]
namespace UpperTheory.V.Ws
theorem _root_.solution (x y t : R) : SuppM qQ (uQ x y t) := by
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h1 | exact absurd (by decide) h2
end UpperTheory.V.Ws
