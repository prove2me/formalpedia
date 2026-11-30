-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.linCombIso_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:04:07.461072+00:00
-- url     : https://prove2.me/submissions/26da2621-01b1-47a7-ac5d-6dde509b058a

import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Theorems.hex_f8.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_res
import Theorems.hex_5c.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_wu_gen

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y : Scheme.{0}} {L M : LB X}
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (w : LB.Iso L M) (hw : w.IsGen) {K : Type} [Fintype K] (φ : K → (Y ⟶ X))
    (ε : K → ℤ) : (LB.linCombIso w φ ε).IsGen := by
  intro i j
  have hW : ∀ k, (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i ⊓
      (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j ≤
      φ k ⁻¹ᵁ ((M.U (i.1 k) ⊓ L.U (i.2 k)) ⊓ (M.U (j.1 k) ⊓ L.U (j.2 k))) := fun k y hy =>
    And.intro
      (And.intro (LB.wchart_le M φ i.1 k (And.left (And.left hy)))
        (LB.wchart_le L φ i.2 k (And.right (And.left hy))))
      (And.intro (LB.wchart_le M φ j.1 k (And.left (And.right hy)))
        (LB.wchart_le L φ j.2 k (And.right (And.right hy))))
  have e1 := linCombIso_res w φ ε i (inf_le_left :
    (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i ⊓
      (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j ≤
      (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i)
  have e2 := linCombIso_res w φ ε j (inf_le_right :
    (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i ⊓
      (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j ≤
      (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j)
  have e3 := res_linComb_g_eq_prod_tr_zpow M φ ε i.1 j.1 (V := (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i ⊓
      (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j)
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  have e4 := res_linComb_g_eq_prod_tr_zpow L φ ε i.2 j.2 (V := (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i ⊓
      (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  have e5 := fun k => wu_gen w hw (hW k)
  have e6 : (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).g i j =
      (∏ k, tr M ((LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i ⊓
        (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j) (φ k) (i.1 k) (j.1 k) ^ ε k) *
      (∏ k, tr L ((LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U i ⊓
        (LB.div (LB.LinComb M φ ε) (LB.LinComb L φ ε)).U j) (φ k) (i.2 k) (j.2 k) ^ ε k)⁻¹ := by
    refine Eq.trans ?_ (congrArg₂ (fun x y => x * y⁻¹) e3 e4)
    rfl
  rw [e1, e2, e6]
  simp only [e5, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
end ReciprocityTheory.ChartRestriction.G.DVR
