-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.LBxP.mulGen_pullAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T13:17:21.699201+00:00
-- url     : https://prove2.me/submissions/3ac99400-08a2-4c9e-ba1e-84a3fad8f444

import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_ExistsGenTransfer
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Theorems.hex_bc.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_gen_ext
import Theorems.hex_a0.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_gU_pullAlong
import Theorems.hex_27.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_gU_mulGen
import Theorems.hex_dc.hex_01.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_pullU_res__1e3fd2a0fd54
import Theorems.hex_43.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_pullU
import Theorems.hex_f6.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_pullU_congr
import Theorems.hex_53.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_pullU_res
import Theorems.hex_12.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_res
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.LBxP
open Semi
open ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison (gU unit_ext gU_res gU_pullU gU_pullU_congr gU_pullU_res pullU_res')
variable {X X' Y Y' Z Z' : Scheme.{0}}
variable (L : LB X) {K K' : Type} [Fintype K] [Fintype K']
namespace ReciprocityTheory.ChartRestriction.G.Out.LBxP
theorem _root_.solution (F : X' ⟶ X) (h : Y' ⟶ Y) (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ) (ψ : K → (Y' ⟶ X')) (ψ' : K' → (Y' ⟶ X'))
    (hψ : ∀ k, ψ k ≫ F = h ≫ φ k) (hψ' : ∀ k, ψ' k ≫ F = h ≫ φ' k)
    (hψS : ∀ k, Sum.elim ψ ψ' k ≫ F = h ≫ Sum.elim φ φ' k)
    (t : LB.Gen (LB.LinComb L φ ε)) (t' : LB.Gen (LB.LinComb L φ' ε')) :
    GeneratorPullback.pullAlong L F h (Sum.elim φ φ') (Sum.elim ε ε') (Sum.elim ψ ψ') hψS
                      (LB.mulGen L φ ε φ' ε' t t') =
      LB.mulGen (L.pull F) ψ ε ψ' ε' (GeneratorPullback.pullAlong L F h φ ε ψ hψ t)
        (GeneratorPullback.pullAlong L F h φ' ε' ψ' hψ' t') := by
  apply gen_ext
  intro jj y hy
  refine (gU_pullAlong L F h (Sum.elim φ φ') (Sum.elim ε ε') (Sum.elim ψ ψ') hψS _ jj y hy).trans ?_
  refine ((congrArg (Units.map (h.stalkMap y).hom.toMonoidHom)
    (gU_mulGen L φ ε φ' ε' t t' _ (h.base y) _)).trans (map_mul _ _ _)).trans ?_
  refine Eq.trans ?_ (gU_mulGen (L.pull F) ψ ε ψ' ε' _ _ jj y hy).symm
  exact congrArg₂ (· * ·) (gU_pullAlong L F h φ ε ψ hψ t (jj ∘ Sum.inl) y _).symm
    (gU_pullAlong L F h φ' ε' ψ' hψ' t' (jj ∘ Sum.inr) y _).symm
end ReciprocityTheory.ChartRestriction.G.Out.LBxP
