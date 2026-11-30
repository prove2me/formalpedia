-- Prove2me | solution 1 for GlobalTheory.BlochKatoIntegralScalars.toLL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:57:06.53452+00:00
-- url     : https://prove2.me/submissions/c8043f27-3368-4f89-ab64-b68d39cdfc2d

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BlochKatoIntegralScalars
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O₀ : Type} [CommRing O₀] [Algebra ℤ_[l] O₀] [TopologicalSpace O₀]
  (Bw : LocBridge l E Ω Gw O₀) (P : LocPrime l) {m : ℕ}
namespace GlobalTheory.BlochKatoIntegralScalars
theorem _root_.solution : Function.Injective Bw.toLL :=
  Subtype.val_injective.comp Bw.eO.injective
end GlobalTheory.BlochKatoIntegralScalars
