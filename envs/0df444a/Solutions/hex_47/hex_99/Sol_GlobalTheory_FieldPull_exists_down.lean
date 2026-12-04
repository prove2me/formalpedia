-- Prove2me | solution 1 for GlobalTheory.FieldPull.exists_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:39:22.970897+00:00
-- url     : https://prove2.me/submissions/e586825b-e6db-4e53-a179-626333ca8df2

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableClosed
import Definitions.hex_bb.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompRel
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValuesStatement
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOverSubfieldStatement
import Definitions.hex_d8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPairDescentAlgClosedSubfieldStatement
import Definitions.hex_4a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullbackStatement
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Theorems.hex_d8.hex_5d.Thm_GlobalTheory_FieldPull_exact_of_pull
import Theorems.hex_37.hex_bf.Thm_GlobalTheory_FieldPull_exists_pushTate
import Theorems.hex_1b.hex_eb.Thm_GlobalTheory_FieldPull_det_iff
import Theorems.hex_3c.hex_95.Thm_GlobalTheory_FieldPull_exists_values
import Theorems.hex_75.hex_da.Thm_GlobalTheory_ArcPull_fracMap_algebraMap
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_8b.hex_e2.Thm_GlobalTheory_FieldPull_exists_data
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.FieldPull
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull GlobalTheory.TorusExt GlobalTheory.QkPullEquiv
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.FieldPull
theorem _root_.solution (hL : Laws) (hGt : BrGtSt) {K F : Type} [Field K] [IsAlgClosed K] [Field F] [IsAlgClosed F]
    [Algebra (FractionRing K) F] (A' : ArcF D K F) :
    ∃ (K₁ : Type) (_ : Field K₁) (_ : IsAlgClosed K₁) (_ : Countable K₁) (_ : Algebra (FractionRing K₁) F)
      (A : ArcF D K₁ F), Exact (RingHom.id F) A A' := by
  let _ := H.starRing
  have hG := hL.globalFns
  obtain ⟨K₁, _, _, _, β, D₁, hD, _, oa, hx, ho, he, hB, hw⟩ := exists_data hL A'.D₀ A'.oa
  let _ : Algebra (FractionRing K₁) F := ((algebraMap (FractionRing K) F).comp (fracMap β.injective)).toAlgebra
  have hF : ArcPull.Compat β F := fun x => congrArg (algebraMap (FractionRing K) F) (fracMap_algebraMap β.injective x)
  obtain ⟨I, hζ, hev⟩ := exists_pushTate hG hD hx ho (hB A'.bimult) A'.bimult hF A'.I
  obtain ⟨N, ν, hq⟩ := exists_values (F := F) hL hGt D₁ (he A'.even) (hB A'.bimult)
  choose q hq using hq
  let A : ArcF D K₁ F :=
    { D₀ := D₁, oa := oa, even := he A'.even, bimult := hB A'.bimult, w0 := hw _ A'.w0, ρ := A'.ρ, ρ_sq := A'.ρ_sq,
      det := fun τ => (det_iff hD hx ho hF τ _).1 (A'.det τ), I := I,
      N := N, ν := ν, q := fun n a => q n _, hq := fun n a => hq n _, closed := inferInstance }
  exact ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance, A,
    (exact_of_pull hG (A := A) (A' := A') hD hF hx rfl hζ hev).1⟩
end GlobalTheory.FieldPull
