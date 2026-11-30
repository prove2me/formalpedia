-- Prove2me | solution 1 for GlobalTheory.NormValExt.nval_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:03:06.940812+00:00
-- url     : https://prove2.me/submissions/4538ff42-46e3-4ed9-8397-f1b7ddd8dfc3

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_NormValExt_toNat_addVal_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.NormValExt
open IsDiscreteValuationRing
variable {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
namespace GlobalTheory.NormValExt
theorem _root_.solution (l : ℕ) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    Gen.nval R l (a * b) = Gen.nval R l a + Gen.nval R l b := by
  unfold Gen.nval
  rw [toNat_addVal_mul ha hb, Nat.cast_add, add_div]
end GlobalTheory.NormValExt
