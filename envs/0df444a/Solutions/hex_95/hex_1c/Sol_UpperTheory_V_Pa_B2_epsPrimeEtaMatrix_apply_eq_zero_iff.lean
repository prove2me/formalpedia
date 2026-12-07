-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.epsPrimeEtaMatrix_apply_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:34.147277+00:00
-- url     : https://prove2.me/submissions/3d477e68-2a18-41d0-a14a-29c737208bb2

import Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
import Definitions.hex_80.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslDD
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.B2
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n : ℕ}
namespace UpperTheory.V.Pa.B2
theorem _root_.solution {P : Fin g → Matrix (Fin n) (Fin n) X} {Z} {a b} :
    mk2 P Z a b = 0 ↔ (∀ j, P j a b = 0) ∧ Z a b = 0 :=
  ⟨fun h => ⟨fun j => congrArg (fun d : DD X g => d.ep' j) h, congrArg DD.eta h⟩,
    fun h => DD.ext rfl rfl (funext h.1) h.2⟩
end UpperTheory.V.Pa.B2
