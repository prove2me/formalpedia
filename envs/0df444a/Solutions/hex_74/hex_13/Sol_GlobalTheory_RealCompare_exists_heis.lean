-- Prove2me | solution 1 for GlobalTheory.RealCompare.exists_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:30:52.920056+00:00
-- url     : https://prove2.me/submissions/cf65dd0f-ed6a-41b5-8a5f-8f731b72f7ef

import Mathlib
import Definitions.hex_fc.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_UniformityLowerBounds
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_09.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointsOfSquareLevel
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCoset
import Definitions.hex_40.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeisLinear
import Theorems.hex_d8.hex_33.Thm_GlobalTheory_AbLaw_FromCube_symLift
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_VVRank_isTwistPull_of_sv
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealCompare
open GlobalTheory.IndefiniteRowSideFullHecke.UniformityLowerBounds hiding fn PsiNorm
variable {B : Scheme.{0}}
namespace GlobalTheory.RealCompare
theorem _root_.solution (hL : Laws) [IsLocallyNoetherian B] (P : PolAV B) {k : ℕ} (hk : Odd k) (hu : IsUnit (k : Γ(B, ⊤)))
    {T : Over B} {x : T ⟶ P.A} (hx : x ^ k = 1) {U : ThetaGrp P.A P.L k T} (hU : SymLift P.A P.L k k x U)
    (s s' : LB.Sec (LPow P.A P.L k T)) : IsHeis P k x s s' ↔ IsActOf P.A P.L k U s s' := by
  refine ⟨fun ⟨_, U', hU', H⟩ => ?_, fun H => ⟨hx, U, hU, H⟩⟩
  have hc := (hL.symLift B P k hk hu T x hx).2 U U' hU hU'
  have e := hU.pt_eq.trans hU'.pt_eq.symm
  obtain ⟨y, φ, hφ⟩ := U
  obtain ⟨y', φ', hφ'⟩ := U'
  obtain rfl : y = y' := e
  refine VVRank.isTwistPull_of_sv P.A P.isLB hφ fun z J hJ => ?_
  exact (VVRank.sv_of_isTwistPull P.A H _ z hJ).trans
    (congrArg (fun q : ((T ⊗ P.A).left.presheaf.stalk z)ˣ => q.val * _) (val_corr hJ hc _).symm)
end GlobalTheory.RealCompare
