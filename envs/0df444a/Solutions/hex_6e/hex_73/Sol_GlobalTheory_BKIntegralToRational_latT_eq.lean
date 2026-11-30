-- Prove2me | solution 1 for GlobalTheory.BKIntegralToRational.latT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:22:43.219198+00:00
-- url     : https://prove2.me/submissions/ff692872-06a6-419a-a89f-5c089ce36655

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
theorem _root_.solution : latT D i s = Gen.Tgl i s := rfl
end GlobalTheory.BKIntegralToRational
