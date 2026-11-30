-- Prove2me | solution 1 for GlobalTheory.HkSetDesc.torsion_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:39.342804+00:00
-- url     : https://prove2.me/submissions/eb73b035-c945-4210-89da-6b4b1c63b5a1

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends
import Theorems.hex_32.hex_f8.Thm_GlobalTheory_HkSetDesc_card_torsion
import Theorems.hex_a1.hex_98.Thm_GlobalTheory_HkSetDesc_index_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkSetDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.HkSetDesc
theorem _root_.solution {D : Datum H} {k k' : Type} [Field k] [Field k'] {Q Q' : Type} [Group Q] [Group Q']
    {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop} {act' : 𝓞 E → Q' → Q'} {e' : ℕ → Q' → Q' → k'ˣ → Prop}
    (I : TateIso D k Q act e) (I' : TateIso D k' Q' act' e') (r : Q →* Q') (hr : Function.Injective r)
    {n : ℕ} (hn : 0 < n) (y : Q') (hy : y ^ n = 1) : ∃ x, r x = y := by
  have hA := card_torsion I hn
  have hB := card_torsion I' hn
  have : Finite {x : Q' // x ^ n = 1} := Nat.finite_of_card_ne_zero (by rw [hB]; exact index_ne_zero D hn)
  let g : {x : Q // x ^ n = 1} → {x : Q' // x ^ n = 1} := fun x => ⟨r x.1, by rw [← map_pow, x.2, map_one]⟩
  have hg : Function.Injective g := fun a b hab => Subtype.ext (hr (congrArg Subtype.val hab))
  obtain ⟨x, hx⟩ := (hg.bijective_of_nat_card_le (by rw [hA, hB])).2 ⟨y, hy⟩
  exact ⟨x.1, congrArg Subtype.val hx⟩
end GlobalTheory.HkSetDesc
