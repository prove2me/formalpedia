-- Prove2me | solution 1 for GlobalTheory.AbsIrrConstituents.coe_mapRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:21.315752+00:00
-- url     : https://prove2.me/submissions/487292f0-557f-4bf3-8969-c89d48732e40

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingPadicAlgClPlaceStatement
import Definitions.hex_b0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteExtAbsIrrSubStatement
import Definitions.hex_51.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjDoubleBlockOfIsoSubspacesStatement
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRham

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AbsIrrConstituents
namespace GlobalTheory.AbsIrrConstituents
theorem _root_.solution {k L Γ : Type} [CommRing k] [CommRing L] [Group Γ] {a : ℕ} (f : k →+* L)
    (ρ : Γ →* GL (Fin a) k) (g : Γ) :
    ((mapRep f ρ g : GL (Fin a) L) : Matrix (Fin a) (Fin a) L) = (ρ g : Matrix (Fin a) (Fin a) k).map f := rfl
end GlobalTheory.AbsIrrConstituents
