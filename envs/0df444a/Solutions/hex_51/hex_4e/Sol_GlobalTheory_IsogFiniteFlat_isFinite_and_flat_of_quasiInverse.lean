-- Prove2me | solution 1 for GlobalTheory.IsogFiniteFlat.isFinite_and_flat_of_quasiInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:07.290266+00:00
-- url     : https://prove2.me/submissions/9bd1cb23-b631-4f2c-b252-3295ee31c9dc

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFiniteFlat
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatOfIsFiniteOfFlatGeometricFibres
import Definitions.hex_8c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatAbelianSchemeHomOfQuasiInverse
import Theorems.hex_bd.hex_1e.Thm_GlobalTheory_IsogFiniteFlat_flat_of_isFinite_grpHom
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_a5.hex_d3.Thm_GlobalTheory_MulFiniteFlat_isFinite_and_flat_mul
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_flat_of_isFinite_of_flat_geometric_fibres
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsogFiniteFlat
namespace GlobalTheory.IsogFiniteFlat
theorem _root_.solution : ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (A A' : Over S) [GrpObj A]
    [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'], IsAbelianScheme A → IsAbelianScheme A' →
    ∀ (ψ : A ⟶ A') (ψ' : A' ⟶ A) (c : ℕ), c ≠ 0 → IsMonHom ψ → IsMonHom ψ' → ψ ≫ ψ' = (𝟙 A) ^ c →
      ψ' ≫ ψ = (𝟙 A') ^ c → IsFinite ψ.left ∧ Flat ψ.left := by
  intro S _ A A' _ _ _ _ hA hA' ψ ψ' c hc _ _ h1 h2
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hc
  obtain ⟨hfA, -⟩ := GlobalTheory.MulFiniteFlat.isFinite_and_flat_mul S A hA c hc1
  obtain ⟨hfA', -⟩ := GlobalTheory.MulFiniteFlat.isFinite_and_flat_mul S A' hA' c hc1
  have := hA.proper
  have := hA.smooth
  have := hA'.proper
  have := hA'.smooth
  haveI : IsSeparated (ψ'.left ≫ A.hom) := by rw [Over.w]; infer_instance
  haveI : IsSeparated ψ'.left := IsSeparated.of_comp _ A.hom
  haveI : IsSeparated (ψ.left ≫ A'.hom) := by rw [Over.w]; infer_instance
  haveI : IsSeparated ψ.left := IsSeparated.of_comp _ A'.hom
  haveI : IsFinite (ψ.left ≫ ψ'.left) := by rw [← Over.comp_left, h1]; exact hfA
  haveI : IsFinite (ψ'.left ≫ ψ.left) := by rw [← Over.comp_left, h2]; exact hfA'
  have hf : IsFinite ψ.left := IsFinite.of_comp _ ψ'.left
  have hf' : IsFinite ψ'.left := IsFinite.of_comp _ ψ.left
  refine ⟨hf, GlobalTheory.flat_of_isFinite_of_flat_geometric_fibres S A A' ψ inferInstance inferInstance hf
    fun K _ _ t => ?_⟩
  have hB := ReciprocityTheory.ChartRestriction.G.Out.TLinPf.isAb_pullback t A hA
  have hB' := ReciprocityTheory.ChartRestriction.G.Out.TLinPf.isAb_pullback t A' hA'
  have := hB.smooth
  have := hB'.smooth
  have := GlobalTheory.forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _
    ((Over.pullback t).obj A).hom hB.smooth hB.geomConnected
  have := GlobalTheory.forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _
    ((Over.pullback t).obj A').hom hB'.smooth hB'.geomConnected
  have : IsIntegral ((Over.pullback t).obj A).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback t).obj A).hom
  have : IsIntegral ((Over.pullback t).obj A').left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback t).obj A').hom
  haveI : IsFinite ((Over.pullback t).map ψ).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) (GlobalTheory.AbLaw.MulN.isPullback_baseChange t ψ) hf
  haveI : IsFinite ((Over.pullback t).map ψ').left :=
    MorphismProperty.of_isPullback (P := @IsFinite) (GlobalTheory.AbLaw.MulN.isPullback_baseChange t ψ') hf'
  exact flat_of_isFinite_grpHom K _ _ ((Over.pullback t).map ψ) ((Over.pullback t).map ψ')
end GlobalTheory.IsogFiniteFlat
