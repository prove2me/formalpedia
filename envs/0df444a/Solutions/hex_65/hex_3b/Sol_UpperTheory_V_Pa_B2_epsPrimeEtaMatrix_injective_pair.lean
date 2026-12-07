-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.epsPrimeEtaMatrix_injective_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:47.750747+00:00
-- url     : https://prove2.me/submissions/b3087c14-3b0f-4739-935a-6dc16db74d32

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
theorem _root_.solution {P P' : Fin g → Matrix (Fin n) (Fin n) X} {Z Z'} (h : mk2 P Z = mk2 P' Z') : P = P' ∧ Z = Z' :=
  ⟨funext fun j => Matrix.ext fun a b => congrArg (fun M : Matrix (Fin n) (Fin n) (DD X g) => (M a b).ep' j) h,
    Matrix.ext fun a b => congrArg (fun M : Matrix (Fin n) (Fin n) (DD X g) => (M a b).eta) h⟩
end UpperTheory.V.Pa.B2
