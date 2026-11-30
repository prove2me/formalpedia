-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.wg_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:42:35.504358+00:00
-- url     : https://prove2.me/submissions/23841790-2b71-4254-8b93-cffac2769cbd

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {H HK A : Scheme.{0}} {M : LB H} {L : LB A} {j : HK ⟶ H} {φ : HK ⟶ A}
namespace GlobalTheory.ZJ.TestNorm
theorem _root_.solution {w : LB.Iso (L.pull φ) (M.pull j)} (hw : w.IsGen) {Z : Scheme.{0}} (q : Z ⟶ HK) (z : Z)
    {a a' : M.ι} {b b' : L.ι} (ha : j (q z) ∈ M.U a) (ha' : j (q z) ∈ M.U a') (hb : φ (q z) ∈ L.U b)
    (hb' : φ (q z) ∈ L.U b') :
    wg w q z a b = gm (q ≫ j) z _ (M.g a a') * (gm (q ≫ φ) z _ (L.g b b'))⁻¹ * wg w q z a' b' := by
  have hm : q z ∈ (M.pull j).U (fun _ => a) ⊓ (L.pull φ).U (fun _ => b) ⊓
      ((M.pull j).U (fun _ => a') ⊓ (L.pull φ).U (fun _ => b')) :=
    ⟨⟨mem_pull.2 ha, mem_pull.2 hb⟩, mem_pull.2 ha', mem_pull.2 hb'⟩
  have e := congrArg (gm q z _) (hw (fun _ => a, fun _ => b) (fun _ => a', fun _ => b'))
  refine (gm_res q z _ hm _).symm.trans (e.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    ((gm_div (L.pull φ) (M.pull j) q z (fun _ => a, fun _ => b) (fun _ => a', fun _ => b') hm).trans ?_)
    (gm_res q z _ hm _))))
  exact congrArg₂ (fun s t => s * t⁻¹) (gm_pull_g M j q z _ _ hm.1.1 hm.2.1) (gm_pull_g L φ q z _ _ hm.1.2 hm.2.2)
end GlobalTheory.ZJ.TestNorm
