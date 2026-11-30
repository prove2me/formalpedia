-- Prove2me | solution 1 for GlobalTheory.BKIntegralToRational.toOk_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:30:37.498522+00:00
-- url     : https://prove2.me/submissions/0d0f8f2d-1daf-4110-a95c-f0db94cbcd1a

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BKIntegralToRational
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ)
namespace GlobalTheory.BKIntegralToRational
theorem _root_.solution : Function.Injective (toOk D i k) :=
  (D.ntw.Ok_inj i k).comp (D.ntw.O_inj i)
end GlobalTheory.BKIntegralToRational
