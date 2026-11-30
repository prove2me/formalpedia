-- Prove2me | solution 1 for GlobalTheory.ZH.FrameNorm.corr_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:02.35593+00:00
-- url     : https://prove2.me/submissions/ca6d4753-3a75-4e70-b25e-0f8112caf1f8

import Mathlib
import Definitions.hex_0c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValUnitNeZero
import Definitions.hex_b3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitWeightZeroIntegralCoordsStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormConstSec
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fe.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPosIsGreatestNormMulVecOnKer
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_ef.hex_cf.Thm_GlobalTheory_ZH_FrameNorm_le_wchart
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.ZH.FrameNorm
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FrameNorm
open CrdCalc
variable {C : Type} [Field C] {X Y : Scheme.{0}}
namespace GlobalTheory.ZH.FrameNorm
theorem _root_.solution {L : LB X} {I I' : Type} [Fintype I] [Fintype I'] {φ : I → (Y ⟶ X)} {ε : I → ℤ}
    {φ' : I' → (Y ⟶ X)} {ε' : I' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
    (h : LB.Gen.Corr L φ ε φ' ε' t t') (x : Sp C ⟶ Y) (Jc : (Y ⟶ X) → L.ι)
    (hφ : ∀ k, ⊤ ≤ (x ≫ φ k) ⁻¹ᵁ L.U (Jc (φ k))) (hφ' : ∀ k, ⊤ ≤ (x ≫ φ' k) ⁻¹ᵁ L.U (Jc (φ' k))) :
    valR x (LB.wchart L φ fun k => Jc (φ k)) (t.s fun k => Jc (φ k)).val =
      valR x (LB.wchart L φ' fun k => Jc (φ' k)) (t'.s fun k => Jc (φ' k)).val := by
  have hh : ⊤ ≤ x ⁻¹ᵁ ((LB.wchart L φ fun k => Jc (φ k)) ⊓ LB.wchart L φ' fun k => Jc (φ' k)) :=
    fun _ hz => ⟨le_wchart hφ hz, le_wchart hφ' hz⟩
  have e := congrArg (fun u : Γ(Y, _)ˣ => valR x _ u.val)
    (h _ _ (fun _ _ e => congrArg Jc e) (fun _ _ e => congrArg Jc e) fun _ _ e => congrArg Jc e)
  exact (valR_res x inf_le_left hh _).symm.trans (e.trans (valR_res x inf_le_right hh _))
end GlobalTheory.ZH.FrameNorm
