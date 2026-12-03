-- Prove2me | solution 1 for GlobalTheory.UU.UnitCob.exists_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:42.843262+00:00
-- url     : https://prove2.me/submissions/f996a438-2ac1-482c-b96d-ce4c45146285

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompRedIff
import Definitions.hex_f1.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitCoboundaryOfMulCocycleStatement
import Definitions.hex_06.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMemOfPoints
import Theorems.hex_9e.hex_bc.Thm_GlobalTheory_UU_UnitCob_mon_val
import Theorems.hex_76.hex_37.Thm_P2M_GlobalTheory_UU_UnitCob_ev__single_cef5089ffcb9
import Theorems.hex_91.hex_90.Thm_GlobalTheory_UU_UnitCob_chV_comp
import Theorems.hex_2f.hex_af.Thm_GlobalTheory_UU_UnitCob_chV_ext
import Theorems.hex_c9.hex_53.Thm_GlobalTheory_UU_UnitCob_exists_point
import Theorems.hex_1b.hex_ab.Thm_GlobalTheory_UU_RingPoint_exists_ringPoint
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e0.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_over_appTop_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.UU.RingPoint
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.UnitCob
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {Y : Over S}
namespace GlobalTheory.UU.UnitCob
theorem _root_.solution [IsAffine Y.left] (f : Γ((splitTorus S X ⊗ splitTorus S X ⊗ Y).left, ⊤)) :
    ∃ φ : AddMonoidAlgebra Γ(Y.left, ⊤) (X × X), ∀ (Z : Over S) (t t' : Z ⟶ splitTorus S X) (y : Z ⟶ Y),
      (lift t (lift t' y)).left.appTop.hom f = ev₂ t t' y φ := by
  obtain ⟨U, y₀, e, -, he, hU⟩ := exists_ringPoint Y (AddMonoidAlgebra Γ(Y.left, ⊤) (X × X))
    AddMonoidAlgebra.singleZeroRingHom
  obtain ⟨t₀, h₀⟩ := exists_point (S := S) e (mon _ (AddMonoidHom.inl X X))
  obtain ⟨t₁, h₁⟩ := exists_point (S := S) e (mon _ (AddMonoidHom.inr X X))
  refine ⟨e ((lift t₀ (lift t₁ y₀)).left.appTop.hom f), fun Z t t' y => ?_⟩
  obtain ⟨σ, hσ, Hσ⟩ := hU Z y (ev₂ t t' y) fun b => (ev₂_single t t' y 0 b).trans (by simp [chV_zero])
  have a₀ : σ ≫ t₀ = t := chV_ext fun χ => by
    rw [chV_comp, Hσ, h₀, mon_val, ev₂_single]; simp [chV_zero]
  have a₁ : σ ≫ t₁ = t' := chV_ext fun χ => by
    rw [chV_comp, Hσ, h₁, mon_val, ev₂_single]; simp [chV_zero]
  rw [← Hσ, Rosenlicht.over_appTop_comp, comp_lift, comp_lift, a₀, a₁, hσ]
end GlobalTheory.UU.UnitCob
