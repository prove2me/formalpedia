-- Prove2me | solution 1 for P2M_UpperTheory_Comparison__zeroFreeOn_of_chainTied_da528ee7c065
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:55:49.415918+00:00
-- url     : https://prove2.me/submissions/f0fd0af8-0357-4aae-8aef-fd0964e1f1a1

import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Definitions.hex_f2.hex_51.Def_Formalism_SharpRestriction_GlobalSchurBounds_TieGlobal
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
import Theorems.hex_5f.hex_f0.Thm_P2M_UpperTheory_Comparison__tiedCore_of_chainTied_b3b5b3efe7a0
import Theorems.hex_c3.hex_0b.Thm_P2M_UpperTheory_Comparison__zeroFreeOn_of_core_7a998310719b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
namespace UpperTheory.Comparison₂
theorem _root_.solution {Q : PChar → Prop}
    (hW : ∀ ψ, Q ψ → ∃ (Λ : Level) (la : ℝ), ψ ∈ Λ.KEPT ∧ 1 < la ∧
      ChebyshevInequalityAtWindowScale (Fam := FamP) (fun Fm => Fm.toFamCore) (fun Fm => ChainTied Fm) la Λ) : ZeroFreeOn Q :=
  zeroFreeOn_of_core (fun Fm => tiedCore_of_chainTied Fm) hW
end UpperTheory.Comparison₂
