-- Prove2me | solution 1 for GlobalTheory.Pst.stHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:56:14.987153+00:00
-- url     : https://prove2.me/submissions/92aa8051-78a1-4b04-9ab3-d48f42e17d6e

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgEquivRootOfUnityEqPow
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.Pst
theorem _root_.solution (f : P.R.B →ₐ[ℚ_[l]] P.R.B) (y p : Bst P) :
    stHom P f y p = (p.map (f : P.R.B →+* P.R.B)).comp y := by
  rw [comp, eval₂_map]; rfl
end GlobalTheory.Pst
