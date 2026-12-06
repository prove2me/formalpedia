-- Prove2me | solution 1 for GlobalTheory.scalConj_base_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:40:32.112345+00:00
-- url     : https://prove2.me/submissions/a41904ca-3ae5-4d2d-b5f8-1fa55914a21c

import Mathlib
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_08.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScalConjBaseFacts
import Theorems.hex_6e.hex_6f.Thm_Formalism_IndefR_CxPass_definite_kernel_stable
import Theorems.hex_d3.hex_8d.Thm_Formalism_IndefR_CxPass_lift_descent_at_lower_type
import Theorems.hex_1c.hex_cf.Thm_Formalism_IndefR_CxPass_lift_kernel_stable
import Theorems.hex_59.hex_f8.Thm_Formalism_IndefR_CxPass_lift_rationality_of_equivariance
import Theorems.hex_2e.hex_4c.Thm_Formalism_IndefR_CxPass_upper_level_lift_at_lower_type
import Theorems.hex_ed.hex_01.Thm_Formalism_IndefR_Cx_CxCore_wf
import Theorems.hex_16.hex_07.Thm_Formalism_IndefR_Cx_CxData_cutLifts
import Theorems.hex_5d.hex_ed.Thm_Formalism_IndefR_Cx_CxData_cutStable
import Theorems.hex_85.hex_fa.Thm_Formalism_IndefR_Cx_definite_adjoint_closed
import Theorems.hex_e3.hex_e5.Thm_Formalism_IndefR_Cx_lift_adjoint_closed
import Theorems.hex_d8.hex_1f.Thm_Formalism_IndefR_Cx_lift_coordinates_in_good_part_family
import Theorems.hex_d8.hex_7b.Thm_Formalism_IndefR_Cx_lift_coordinates_in_subspaces
import Theorems.hex_cc.hex_4d.Thm_Formalism_IndefR_Cx_lift_equivariance_of_primitive
import Theorems.hex_2c.hex_f8.Thm_Formalism_IndefR_Cx_lift_isometry_of_norms
import Theorems.hex_5b.hex_55.Thm_Formalism_IndefR_Cx_proviso_of_lift_eigenvalues
import Theorems.hex_cc.hex_c1.Thm_Formalism_IndefR_Links_RealDat3_ewNorm
import Theorems.hex_7b.hex_ab.Thm_Formalism_IndefR_Links_RealDat3_jIsoL_of
import Theorems.hex_30.hex_a6.Thm_Formalism_IndefR_Links_RealDat3_jIsoR_of
import Theorems.hex_7f.hex_c6.Thm_Formalism_IndefR_Links_RealDat3_kFormL_of
import Theorems.hex_e2.hex_b9.Thm_Formalism_IndefR_Links_RealDat3_kFormR_of
import Theorems.hex_aa.hex_1d.Thm_Formalism_IndefR_Links_RealDat3_kForm_of
import Theorems.hex_71.hex_32.Thm_Formalism_IndefR_Links_RealDat3_thmAop_of
import Theorems.hex_ed.hex_30.Thm_Formalism_IndefR_Rat_ratThOfLiftTest
import Theorems.hex_42.hex_be.Thm_Formalism_IndefR_Rat_ratZOfTests
import Theorems.hex_15.hex_6d.Thm_Formalism_IndefR_U2_unitary_two_package
import Theorems.hex_c6.hex_0a.Thm_Formalism_L2_DIV_DefFam3_side_well_formed
import Theorems.hex_1f.hex_10.Thm_Formalism_L2_DIV_FamIn3_side_well_formed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (s : ℕ), A3.fam3.Ok3 s → A3.fam3.TypesSep3 → R.WeakCharacterisation F → (∀ t, (A3.A.fam.R t).OkH ∧ (A3.rowI t).InertRationalAdjoint) → (∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint) → R.PHecke F → R.PGUnit F → R.PGEquiv F → (R.toCx3 F).zs.InBlock → Formalism.IndefR.Rat.RowTest (R.toCx3 F) → Formalism.IndefR.Rat.LiftTest (R.toCx3 F) → Formalism.IndefR.Rat.LiftTestB (R.toCx3 F) false → (∀ hW, HeckeIntertwiningLifts A3 (R.toCx3 F) hW → U2.OntoC A3 (R.toCx3 F) F.P0 F.ψ0 F.P1 F.ψ1 hW) → 0 < R.kap → (∀ i t p, 0 < R.lam3 i t p A3.A.v0) → R.toRealDat.LUnif → R.PLevW F → R.PThmA → (R.toCx3 F).PartsW false → (R.toCx3 F).H5 F.cr false ∧ (R.toCx3 F).RATth F.cr false ∧ (R.toCx3 F).H3W F.cr false ∧ (lv (F.fc (R.toCx3 F).zs) false).Proviso := by
  intro D G _ _ Pl0 I0 T0 A3 Ks _ _ _ R F s hOk hsep hC hR hL hH hU hE hblk hrt hlt hltb honto hk hl hun hlev hA hsum
  have kR := RealDat3.kFormR_of (F := F) hC.base.models
  have kL := RealDat3.kFormL_of (F := F) hC.base.models
  have jR := RealDat3.jIsoR_of (F := F) hC.base.models
  have jL := RealDat3.jIsoL_of (F := F) hC.base.models
  have thR := hH.1.choose_spec
  have thL := hH.2.choose_spec
  have st : (R.toCx3 F).zs.Stable := CxData.cutStable (R.toCx3 F) kR kL
    (Formalism.IndefR.CxPass.definite_kernel_stable kR hE.1 thR) (Formalism.IndefR.CxPass.lift_kernel_stable kL hE.2 thL)
    (definite_adjoint_closed hOk hR kR jR) (lift_adjoint_closed hOk hL kL jL)
  have wf := A3.side_well_formed hOk F.P0 F.ψ0 (R.toCx3 F).zs st hblk hsep
  have rz : (R.toCx3 F).RatZ := Formalism.IndefR.Rat.ratZOfTests (R.toCx3 F) (cvOf3 A3 F.P0 F.ψ0 F.P1 F.ψ1) kR kL jR jL hrt hlt
  have eig0 := (U2.unitary_two_package A3 (R.toCx3 F) s F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc hH.2.choose (R.gWx F) hOk kR kL jR jL hrt hlt hL thL hU.2 hE.2 hlev hsum (honto _ thL)).1
  have kf := RealDat3.kForm_of (F := F) hun false
  let X' : CxData A3.fam3.amb3 := { R.toCx3 F with lam := fun j t p _ => (R.toCx3 F).lam j t p A3.fam3.base3.v0 }
  have h5 : (R.toCx3 F).H5 F.cr false := (CxData.cutLifts X' (crdOf3 A3 F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc) (cvOf3 A3 F.P0 F.ψ0 F.P1 F.ψ1) false wf
    ⟨fun _ => hk, fun j t p _ => hl j t p, RealDat.nP_pos⟩ kf
    (lift_isometry_of_norms hOk jL ⟨rfl, rfl⟩ false) (lift_coordinates_in_subspaces (R.toCx3 F) false) (lift_coordinates_in_good_part_family (R.toCx3 F) false)
    (Formalism.IndefR.CxPass.lift_rationality_of_equivariance hOk kL jL rz hU.2 hE.2 false)
    (Formalism.IndefR.CxPass.lift_descent_at_lower_type hOk kL jL rz hU.2 hE.2 hlev)
    (Formalism.IndefR.CxPass.upper_level_lift_at_lower_type hOk kL jL hU.2 hE.2 hlev)
    (RealDat3.thmAop_of hC.phase hA false) hsum).1
  exact ⟨h5, Formalism.IndefR.Rat.ratThOfLiftTest (R.toCx3 F) _ false hltb h5 kf (RealDat3.ewNorm false) (RealDat.nP_pos false),
    lift_equivariance_of_primitive F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc kL st hOk thL false,
    proviso_of_lift_eigenvalues A3 (R.toCx3 F) hOk (fun j => hL j A3.A.fam.μ0) F.P0 F.ψ0 eig0⟩
end GlobalTheory
