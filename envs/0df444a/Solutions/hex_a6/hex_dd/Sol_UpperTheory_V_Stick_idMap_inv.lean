-- Prove2me | solution 1 for UpperTheory.V.Stick.idMap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:44:48.028745+00:00
-- url     : https://prove2.me/submissions/baaadcf9-81d3-40d9-b11b-078c91830859

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.Stick
variable (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
namespace UpperTheory.V.Stick
theorem _root_.solution (I : nonZeroDivisors (Ideal (𝓞 K))) (b : (ZMod M)ˣ) :
    (idMap (sg M K b)⁻¹.toRingEquiv I).1 = conjI M K I.1 b :=
  Ideal.map_symm (sgO M K b)
end UpperTheory.V.Stick
