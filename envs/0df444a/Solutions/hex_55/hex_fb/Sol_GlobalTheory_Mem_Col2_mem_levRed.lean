-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.mem_levRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:08.471935+00:00
-- url     : https://prove2.me/submissions/fd10c21d-a980-4472-881c-31cf289e8377

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} (l : Lev (𝓞 E ⧸ P.asIdeal) K n) (k : GLint E n P) :
    k ∈ (levRed P l).H ↔ redGL n P k ∈ l.H := Iff.rfl
end GlobalTheory.Mem.Col2
