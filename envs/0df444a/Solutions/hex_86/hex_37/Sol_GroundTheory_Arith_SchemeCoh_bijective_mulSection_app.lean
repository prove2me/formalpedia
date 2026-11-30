-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.bijective_mulSection_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:58:13.642189+00:00
-- url     : https://prove2.me/submissions/ed11091e-463b-475d-8d50-83bd5c91ab94

import Mathlib
import Definitions.hex_8c.hex_cf.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RestrictTensor
import Definitions.hex_89.hex_08.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SectionTensor
import Theorems.hex_73.hex_b3.Thm_GroundTheory_Arith_SchemeCoh_bijective_app_of_factor
import Theorems.hex_66.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_preMod_map_mulSection
import Theorems.hex_ff.hex_17.Thm_GroundTheory_Arith_SchemeCoh_W_tensorToSheaf
import Theorems.hex_d6.hex_51.Thm_GroundTheory_Arith_SchemeCoh_resM_resM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory TensorProduct
universe u
noncomputable section
variable {X : Scheme.{u}}
variable (M L : X.Modules) (s : Γ(L, ⊤))
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {W : X.Opens}
    (hs : IsBasisOn ((preMod X).obj L) W (resM ((preMod X).obj L) le_top s)) :
    ∀ V ≤ W, Function.Bijective ((mulSection M L s).app V) := by
  refine bijective_app_of_factor _ (tensorSection M L s) (tensorToSheaf M L) (W_tensorToSheaf M L)
    (preMod_map_mulSection M L s) ?_
  intro V hV
  have e0 : resM ((preMod X).obj L) hV (resM ((preMod X).obj L) le_top s) =
      resM ((preMod X).obj L) (le_top : V ≤ ⊤) s := resM_resM _ le_top hV s
  let e : ringOn X V ≃ₗ[ringOn X V] ((preMod X).obj L).obj (op V) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ringOn X V) _
      (resM ((preMod X).obj L) hV (resM ((preMod X).obj L) le_top s))) (hs V hV)
  let E := (TensorProduct.rid (ringOn X V) (((preMod X).obj M).obj (op V))).symm ≪≫ₗ
    e.lTensor (((preMod X).obj M).obj (op V))
  have hE : ∀ m, E m = (tensorSection M L s).app (op V) m := by
    intro m
    change m ⊗ₜ e 1 = m ⊗ₜ resM ((preMod X).obj L) (le_top : V ≤ ⊤) s
    congr 1
    exact (one_smul (ringOn X V) _).trans e0
  have : ⇑((tensorSection M L s).app (op V)) = E := funext fun m => (hE m).symm
  rw [this]
  exact E.bijective
end GroundTheory.Arith.SchemeCoh
