-- Prove2me | solution 1 for GlobalTheory.ZH.FrameNorm.ev_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:51:26.059524+00:00
-- url     : https://prove2.me/submissions/30541123-5122-44ce-88f3-a900c36ef193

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
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_ef.hex_cf.Thm_GlobalTheory_ZH_FrameNorm_le_wchart
import Theorems.hex_5c.hex_50.Thm_GlobalTheory_ZH_FrameNorm_val_zpow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
namespace GlobalTheory.ZH.FrameNorm
theorem _root_.solution (a : S.Gam) (m : ρ.P.L.ι) (hm : ⊤ ≤ (spMap y₀ ≫ (ρ.pt a).left) ⁻¹ᵁ ρ.P.L.U m) (i : S.J) :
    valR (spMap y₀ ≫ (ptSecT ρ.P.A (ρ.pt a)).left)
        (LB.wchart ρ.P.L (fun _ : Fin 1 => (snd (baseOver (Sp S.R)) ρ.P.A).left) fun _ => m) ((ρ.s i).f fun _ => m) =
      y₀ ⟨S.ev a i, S.ev_mem a i⟩ * valR (spMap y₀) (LB.wchart ρ.P.L (fun _ : Fin 1 => (ρ.pt a).left) fun _ => m)
        ((ρ.fr a).s fun _ => m).val ^ S.N := by
  have hw : ⊤ ≤ spMap y₀ ⁻¹ᵁ LB.wchart ρ.P.L (fun _ : Fin 1 => (ρ.pt a).left) fun _ => m := le_wchart fun _ => hm
  have e := congrArg (valR (spMap y₀) _) (ρ.ev_val i a fun _ => m)
  refine (GlobalTheory.Points.valR_appLE (spMap y₀) _ (val_le _ _ _ _) hw _).symm.trans (e.trans ?_)
  refine (valR_mul _ _ hw _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (valR_res _ le_top hw _).trans (GlobalTheory.Points.valR_specMap (CommRingCat.ofHom y₀) _)
  · exact (val_zpow _ hw _ _).trans (zpow_natCast _ _)
end GlobalTheory.ZH.FrameNorm
