-- Prove2me | solution 1 for UpperTheory.Gal.W2.Seed.Arith.datum_toG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:05.576825+00:00
-- url     : https://prove2.me/submissions/8c23e758-81f7-4aff-a63c-9265457e2829

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_DatumToG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.W2 UpperTheory.Gal.W2.Seed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open UpperTheory.Gal.W2.Seed.Arith
variable (A : Arith E)
namespace UpperTheory.Gal.W2.Seed.Arith
theorem _root_.solution {n : ℕ} (h : A.Facts n) (q q' : ℕ) [Fact q.Prime] [Fact q'.Prime] (hs hp hs' hp') :
    (A.datum h q hs hp).toG = (A.datum h q' hs' hp').toG := rfl
end UpperTheory.Gal.W2.Seed.Arith
