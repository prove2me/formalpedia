-- Prove2me | solution 1 for Formalism.L2.Pj.lawsCore_coreOfP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:29.004684+00:00
-- url     : https://prove2.me/submissions/f504da99-7649-44ea-87ce-ae9dcd3aa5e4

import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Theorems.hex_0c.hex_24.Thm_Formalism_L2_Pj_BaseRows_evalWD
import Theorems.hex_0b.hex_cb.Thm_Formalism_L2_Pj_BaseRows_wtField
import Theorems.hex_6c.hex_2b.Thm_Formalism_L2_Pj_BaseRows_intDiagUnit
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_Pj_adelMeas_of_aut
import Theorems.hex_fd.hex_d7.Thm_Formalism_L2_Pj_aeDom_of
import Theorems.hex_00.hex_89.Thm_Formalism_L2_Pj_cuspFD_of
import Theorems.hex_78.hex_27.Thm_Formalism_L2_Pj_cusp_L2_of_measurable
import Theorems.hex_b6.hex_4f.Thm_Formalism_L2_Pj_cusp_mul_of_M5
import Theorems.hex_66.hex_0d.Thm_Formalism_L2_Pj_dict_dom_of
import Theorems.hex_43.hex_26.Thm_Formalism_L2_Pj_finVol_alt
import Theorems.hex_3d.hex_fe.Thm_Formalism_L2_Pj_goodEmb_val
import Theorems.hex_aa.hex_14.Thm_Formalism_L2_Pj_intFrNe_of
import Theorems.hex_f4.hex_ec.Thm_Formalism_L2_Pj_isLevelK_kfW
import Theorems.hex_09.hex_db.Thm_Formalism_L2_Pj_l2Def_of_cusp
import Theorems.hex_57.hex_a6.Thm_Formalism_L2_Pj_rdDomInj_of
import Theorems.hex_e9.hex_c8.Thm_Formalism_L2_Pj_rdIndep_of
import Theorems.hex_30.hex_99.Thm_Formalism_L2_Pj_supDef_of
import Theorems.hex_37.hex_a1.Thm_Formalism_L2_Pj_testRd_of
import Theorems.hex_6e.hex_7f.Thm_Formalism_L2_Pj_unitIndep_of
import Theorems.hex_4d.hex_ff.Thm_Formalism_L2_Pj_volPair_of_tie
import Theorems.hex_2a.hex_b2.Thm_Formalism_L2_Theta_VolTieG_volTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open MeasureTheory
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {Q : Par D} (B : BaseRows Q) (pk : ∀ j σ, PkgT Q j σ)
    (hS : ∀ j, InR D j → ∀ σ, GoodEmb Q.c σ → PkgOK2 Q j σ (pk j σ)) (hQ : Q.Pins) :
    LawsCore (coreOfP Q pk B.half.choose) := by
  have h0 : GoodEmb Q.c Q.c.F.val.toRingHom := goodEmb_val Q.c
  have hT : ∀ j, InR D j → ∀ σ, GoodEmb Q.c σ → TestRd (Q.Xo j) Q.c ((coreOfP Q pk B.half.choose).U j) σ :=
    fun j hj σ hσ => testRd_of (Q.Xo j) Q.c ((coreOfP Q pk B.half.choose).U j) σ (B.evalWD j hj)
      (hS j hj σ hσ).unf (B.bcEx j hj σ hσ) (B.wtC j hj σ hσ)
  have hsup : ∀ j, InR D j → SupDef (Q.Xo j) Q.c ((coreOfP Q pk B.half.choose).U j) :=
    fun j hj => supDef_of _ _ _ (rdDomInj_of _ _ _ fun σ hσ => hT j hj σ hσ)
  have hL2 : ∀ j (hj : InR D j) σ (hσ : GoodEmb Q.c σ), CuspL2 ((coreOfP Q pk B.half.choose).U j) σ (D.sp.W j)
      ((coreOfP Q pk B.half.choose).dict j σ) ((coreOfP Q pk B.half.choose).mu j σ) := by
    intro j hj σ hσ
    obtain ⟨th, hr, -, hd⟩ := (hS j hj σ hσ).dictU
    exact cusp_L2_of_measurable hσ (dict_dom_of hd) (hS j hj σ hσ).muUnit (adelMeas_of_aut (Q.Xo j) Q.c (hS j hj σ hσ).adelAut)
  exact
    { pins := hQ
      half := B.half.choose_spec
      evalWD := B.evalWD
      unf := fun j hj σ hσ => (hS j hj σ hσ).unf
      unTest := fun j hj σ hσ => (hS j hj σ hσ).unTest
      chiTriv := fun j hj σ hσ _ _ _ k γ _ => (hS j hj σ hσ).chi1 k _ γ
      dictU := fun j hj σ hσ => (hS j hj σ hσ).dictU
      spaceW := fun _ _ _ _ => rfl
      levelK := fun j hj _ _ => isLevelK_kfW (B.levGrp j hj)
      xiAbs := fun j hj σ hσ => (hS j hj σ hσ).xiAbs
      muUnit := fun j hj σ hσ => (hS j hj σ hσ).muUnit
      muCont := fun j hj σ hσ => (hS j hj σ hσ).muCont
      finVol := fun j _ _ _ => finVol_alt B.volTie j
      cuspFD := fun j hj => cuspFD_of _ _ _ _ h0 (rdIndep_of _ _ _ _ (hT j hj _ h0)) (hS j hj _ h0).holFD
      supDef := hsup
      cuspidalL2Subspace := hL2
      l2Def := fun j hj σ hσ => by
        obtain ⟨th, hr, -, hd⟩ := (hS j hj σ hσ).dictU
        exact l2Def_of_cusp hσ (hsup j hj)
          (aeDom_of (hS j hj σ hσ).adelAut (finVol_alt B.volTie j) (volPair_of_tie B.volTie _ (D.sp.W_sig j))
            (hS j hj σ hσ).muUnit hd) (hL2 j hj σ hσ)
      unitIndep := fun j hj => unitIndep_of (B.wtField j hj) (B.intDiagUnit j hj)
      ptNe := fun j hj => intFrNe_of (B.algPtLa j hj) (B.intFrExt j hj)
      cuspMul := fun j _ => cusp_mul_of_M5 B.m5 _
      latZ := fun j hj => (hS j hj _ h0).latZ rfl
      cuNe := fun j hj => (hS j hj _ h0).cuNe rfl
      expo := fun j hj => (hS j hj _ h0).expo rfl }
end Formalism.L2.Pj
