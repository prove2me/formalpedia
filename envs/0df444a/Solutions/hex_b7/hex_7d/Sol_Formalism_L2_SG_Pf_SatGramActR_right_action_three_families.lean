-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActR.right_action_three_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:56:34.786728+00:00
-- url     : https://prove2.me/submissions/67abda48-cde9-4c70-a880-446c870c5d4e

import Mathlib
import Definitions.hex_5e.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActR
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Definitions.hex_ed.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLChi
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Theorems.hex_99.hex_67.Thm_Formalism_L2_SG_Pf_SatGramActR_hsR_emb
import Theorems.hex_6e.hex_da.Thm_Formalism_L2_SG_Pf_SatGramActR_autFConjN_holds
import Theorems.hex_aa.hex_ae.Thm_Formalism_L2_SG_Pf_SatGramActR_ooR_holds
import Theorems.hex_3d.hex_ce.Thm_Formalism_L2_SG_Pf_SatGramActR_chiNR_holds
import Theorems.hex_5f.hex_fb.Thm_Formalism_L2_SG_Pf_SatGramActR_kOf_mul_right
import Theorems.hex_5a.hex_ce.Thm_Formalism_L2_SG_Pf_SatGramActR_roset_mul_aut
import Theorems.hex_0e.hex_0b.Thm_Formalism_L2_SG_Closed_AdmPar_holds
import Theorems.hex_03.hex_c0.Thm_Formalism_L2_SG_Full_Full_frameTie
import Theorems.hex_dc.hex_0f.Thm_Formalism_L2_SG_NormCut_good_inv
import Theorems.hex_8c.hex_82.Thm_Formalism_L2_SG_NormCut_levi_inv
import Theorems.hex_89.hex_09.Thm_Formalism_L2_SG_NormCut_levi_mul
import Theorems.hex_ae.hex_74.Thm_Formalism_L2_SG_Pf_SatGramActL_ChiLeft_kBB_mem
import Theorems.hex_3d.hex_0a.Thm_Formalism_L2_SG_Pf_SatGramActL_betaLift_holds
import Theorems.hex_67.hex_fd.Thm_Formalism_L2_SG_Pf_SatGramActL_fundOf_spec
import Theorems.hex_2f.hex_84.Thm_Formalism_L2_SG_Pf_SatGramActL_satGramActLIota_kB_good
import Theorems.hex_20.hex_77.Thm_Formalism_L2_SG_Pf_SatGramActR_tmap_cls
import Theorems.hex_bf.hex_7b.Thm_Formalism_L2_SG_Pf_SatGramActR_toTerm_tmap
import Theorems.hex_df.hex_27.Thm_Formalism_L2_SG_Pf_SatGramRep_ampN_of_mk
import Theorems.hex_79.hex_b5.Thm_Formalism_L2_SG_Pf_SatGramRep_iotaOf_of_mk
import Theorems.hex_90.hex_62.Thm_Formalism_L2_SG_Pf_SatGramRep_mem_fam_iff
import Theorems.hex_57.hex_d1.Thm_Formalism_L2_SG_Pf_fundExistsC_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open Matrix
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.SatGramRep
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.SatGramActL
namespace Formalism.L2.SG.Pf.SatGramActR
theorem _root_.solution (hB : ChiNBiAll) (hIR : IotaRepC) (hAR : AmpRepNC) : RightActC' := by
  intro D X Y u u' hOI _ _ S hS q b hb
  obtain ⟨γ, hk, rfl⟩ := hb
  have hk' : kB (Y.cs u') q.2.1 γ ∈ X.B.I.Kset := hk
  obtain ⟨β, hx, hβ⟩ := betaLift_holds D X u' (Y.what₂ u') (Y.cs u') q.2.1 q.2.2 γ hk'
  have hs : (γ : X.B.I.GA).1 ∈ Hinf X u' := (Subgroup.mem_prod.1 (Subgroup.mem_inf.1 γ.2).2).1
  have hF := Formalism.L2.SG.Pf.fundExistsC_holds D X Y u u'
  have hl' : ∀ t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'), positionT t = q → t.lam' = q.2.1 :=
    fun t ht => congrArg (fun r => (r.2 : Submodule (𝓞 D.host.E) (VS D).V)) ht
  refine ⟨tequiv (what₂ := Y.what₂ u) (rows' := Y.what₂ u') (γ : X.B.I.GA) β autFConjN_holds hx,
    hsR (piUe u' (γ : X.B.I.GA).1 hs), ?_, ?_, ?_⟩
  · intro t
    show (t ∈ S ∧ positionT t = q) ↔
      (tmap (γ : X.B.I.GA) β autFConjN_holds hx t ∈ S ∧ positionT (tmap (γ : X.B.I.GA) β autFConjN_holds hx t) = q)
    have hsl : positionT (tmap (γ : X.B.I.GA) β autFConjN_holds hx t) = positionT t := rfl
    rw [hsl, mem_fam_iff Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') (toTerm_tmap _ β _ hx t) S hS]
  · intro t _ ht
    have hβt : β ∈ Formalism.L2.SG.Saturated.AutF t.lam' (lf D (X.Fu u')) := (hl' t ht) ▸ hβ
    have hkt : kB (Y.cs u') t.lam' γ ∈ X.B.I.Kset := (hl' t ht) ▸ hk'
    show iotaOf Y.TR (Y.cs u) (Y.cs u') (tmap (γ : X.B.I.GA) β autFConjN_holds hx t) =
      iotaOf Y.TR (Y.cs u) (Y.cs u') t * (levi Y.TR (kB (Y.cs u') q.2.1 γ))⁻¹
    rw [iotaOf_of_mk (hIR D X Y u u') (tmap (γ : X.B.I.GA) β autFConjN_holds hx t)
      (rmul (γ : X.B.I.GA) β hx hβt t.rep) (tmap_cls _ β _ hx t hβt)]
    rw [iotaOf_of_mk (hIR D X Y u u') t t.rep (Quot.out_eq t.cls).symm]
    have e1 : (rmul (γ : X.B.I.GA) β hx hβt t.rep).1.1 = t.rep.1.1 * (γ : X.B.I.GA)⁻¹ := rfl
    have e2 : ((((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) * X.xu u')⁻¹ * ((γ : X.B.I.GA)⁻¹).2 *
        (((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) * X.xu u')) = (kB (Y.cs u') t.lam' γ)⁻¹ := by
      have eg : (γ : X.B.I.GA).2 = (iotaF X u' γ : X.B.I.Gf) := rfl
      rw [Prod.snd_inv, eg]
      unfold kB
      group
    have hG1 : Good X (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
        ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) t.rep.1.1) :=
      Formalism.L2.SG.Closed.AdmPar_holds (Y.cs u) (Y.cs u') (Formalism.L2.SG.Full.Full.frameTie (X := X) u u') t
    have hG2 : Good X (kB (Y.cs u') t.lam' γ) := satGramActLIota_kB_good (Y.cs u') t.lam' γ hkt
    show levi Y.TR (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
        ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) (t.rep.1.1 * (γ : X.B.I.GA)⁻¹)) = _
    rw [kOf_mul_right, e2, levi_mul Y.TR hG1 (good_inv X hG2), levi_inv Y.TR hG2]
    have hq2 : kB (Y.cs u') (q.2 : Submodule (𝓞 D.host.E) (VS D).V) γ = kB (Y.cs u') t.lam' γ := by rw [hl' t ht]
    rw [hq2]
  · intro t _ ht
    have hβt : β ∈ Formalism.L2.SG.Saturated.AutF t.lam' (lf D (X.Fu u')) := (hl' t ht) ▸ hβ
    have hkt : kB (Y.cs u') t.lam' γ ∈ X.B.I.Kset := (hl' t ht) ▸ hk'
    show Formalism.L2.SG.PackageTie.hsEmb (ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u')
        (tmap (γ : X.B.I.GA) β autFConjN_holds hx t)) =
      hsR (piUe u' (γ : X.B.I.GA).1 hs) (Formalism.L2.SG.PackageTie.hsEmb (ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') t))
    have hft := fundOf_spec hF t
    have hΩ : IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') t.lam t.lam' (rmul (γ : X.B.I.GA) β hx hβt t.rep).1.2)
        (FundOf t) := by
      have e := roset_mul_aut (X := X) (F0 := X.Fu u) (Λ := t.lam) hβt t.rep.1.2
      convert hft using 2
      exact e
    rw [ampN_of_mk (Y.FN u) (Y.FN u') (hAR D X Y u u') hF hOI (tmap (γ : X.B.I.GA) β autFConjN_holds hx t)
      (rmul (γ : X.B.I.GA) β hx hβt t.rep) (tmap_cls _ β _ hx t hβt) (FundOf t) hΩ]
    rw [ampN_of_mk (Y.FN u) (Y.FN u') (hAR D X Y u u') hF hOI t t.rep (Quot.out_eq t.cls).symm (FundOf t) hft]
    rw [hsR_emb]
    refine congrArg (fun A => Formalism.L2.SG.PackageTie.hsEmb A) ?_
    have e1 : (rmul (γ : X.B.I.GA) β hx hβt t.rep).1.1 = t.rep.1.1 * (γ : X.B.I.GA)⁻¹ := rfl
    have e2 : ((((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) * X.xu u')⁻¹ * ((γ : X.B.I.GA)⁻¹).2 *
        (((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) * X.xu u')) = (kB (Y.cs u') t.lam' γ)⁻¹ := by
      have eg : (γ : X.B.I.GA).2 = (iotaF X u' γ : X.B.I.Gf) := rfl
      rw [Prod.snd_inv, eg]
      unfold kB
      group
    have hκ := ChiLeft.kBB_mem Y u u' t.mem t.mem' t.rep
    have eχ : chiN X (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
        ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) (t.rep.1.1 * (γ : X.B.I.GA)⁻¹)) =
        chiN X (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
          ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) t.rep.1.1) := by
      rw [kOf_mul_right, e2]
      exact chiNR_holds hB D X u' ((Y.cs u').h ((Y.cs u').base t.lam')) γ _ hκ hkt
    have eO : (t.rep.1.1 * (γ : X.B.I.GA)⁻¹).1 = t.rep.1.1.1 * ((γ : X.B.I.GA).1)⁻¹ := by
      rw [Prod.fst_mul, Prod.fst_inv]
    have hU : (((piUe u' (γ : X.B.I.GA).1 hs).symm.toContinuousLinearEquiv : X.Vpi u' →L[ℂ] X.Vpi u')) =
        X.piU u' ((γ : X.B.I.GA).1)⁻¹ := by
      ext v; rfl
    show ((scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) •
        (chiN X (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
          ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) (t.rep.1.1 * (γ : X.B.I.GA)⁻¹)) •
          (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
           OO (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf t) (X.Wu u) (X.Wu u')
            (t.rep.1.1.1 * ((γ : X.B.I.GA).1)⁻¹))) = _
    rw [eχ, ooR_holds D X u u' γ (FundOf t) t.rep.1.1.1, hU]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp]
end Formalism.L2.SG.Pf.SatGramActR
