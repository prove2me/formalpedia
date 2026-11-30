-- Prove2me | solution 1 for GlobalTheory.AlphaPair.AlphaPt.pairsTriv_iff_cubWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:14.935133+00:00
-- url     : https://prove2.me/submissions/1a42f7ae-11b4-40e8-a862-4e2f69a22e48

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_MulSelfEqOneOfWeilIsInv
import Definitions.hex_63.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SemiAbelianAxisTangent
import Definitions.hex_2f.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Jets_CubWeilOneIffPairOne
import Theorems.hex_3d.hex_73.Thm_GlobalTheory_AlphaPair_PairOne_cubWeil
import Theorems.hex_59.hex_13.Thm_GlobalTheory_AlphaPair_PairOne_of_cubWeil
import Theorems.hex_0a.hex_d4.Thm_GlobalTheory_UU_BiTriv_cubWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlphaPair
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
variable {k : Type} [Field k] {κ : Sp k ⟶ S} {l : ℕ}
namespace GlobalTheory.AlphaPair
namespace AlphaPt
theorem _root_.solution [CharP k l] {L : RigLB G} (c : CubicalStr G L) (α : AlphaPt G κ l) (hl : l ≠ 0) :
    α.PairsTriv c ↔ ∀ (B : Type) [CommRing B] [Algebra k B] [Module.Finite k B] (aug : B →ₐ[k] k),
      (∀ b, aug b = 0 → IsNilpotent b) → ∀ (s : B) (_ : s ^ 2 = 0) (h : s ^ l = 0) (y : overAt κ B ⟶ G),
        Formalism.L2.Pj.homAt κ aug ≫ y = 1 → y ^ l = 1 → GlobalTheory.UU.CubWeil c l (α.pt B s h) y 1 :=
  ⟨fun H B _ _ _ aug ha s hs h y hy hyl => (H B aug ha s hs h y hy hyl).cubWeil (α.pt_pow_eq_one hl B s h) hyl,
    fun H B _ _ _ aug ha s hs h y hy hyl => PairOne.of_cubWeil (H B aug ha s hs h y hy hyl)⟩
end AlphaPt
end GlobalTheory.AlphaPair
