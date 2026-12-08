-- Prove2me | solution 3 for Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:57:52.567367+00:00
-- url     : https://prove2.me/submissions/b4c3b3f5-8404-484b-b9a1-cf6d949d54af

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TypePrimeCongruences Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
theorem solution (A : Matrix (Fin R.r) (Fin R.r) (N.O i)) (u : Fin R.r → KK N i) :
    matQ N A (Submodule.Quotient.mk u) = Submodule.Quotient.mk ((A.map (toK N i)).mulVec u) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold matQ; try unfold Submodule.Quotient.mk; try unfold A.map; first | rfl | omega | ring | norm_num | simp_all | grind)
