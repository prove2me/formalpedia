-- Prove2me | solution 1 for GlobalTheory.Proof.GaloisEmbeddingCount.card_ringHom_of_isGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:48:13.494952+00:00
-- url     : https://prove2.me/submissions/bafa00b6-cab4-44c8-a671-bf10b0b42bdd

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.GaloisEmbeddingCount
namespace GlobalTheory.Proof.GaloisEmbeddingCount
theorem _root_.solution (E F : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Field F]
    (φ : E →+* F) : Nat.card (E →+* F) = Module.finrank ℚ E := by
  haveI : CharZero F := (RingHom.charZero_iff φ.injective).1 inferInstance
  letI : Algebra E F := φ.toAlgebra
  haveI : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [Nat.card_congr (RingHom.equivRatAlgHom E F), Nat.card_congr (Normal.algHomEquivAut ℚ F E),
    IsGalois.card_aut_eq_finrank]
end GlobalTheory.Proof.GaloisEmbeddingCount
