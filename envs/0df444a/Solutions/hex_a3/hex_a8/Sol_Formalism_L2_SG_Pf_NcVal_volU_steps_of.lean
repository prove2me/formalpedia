-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.volU_steps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:22:49.794226+00:00
-- url     : https://prove2.me/submissions/3e259e44-d12c-48b7-9ab0-691044ab9981

import Mathlib
import Definitions.hex_95.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUArith
import Definitions.hex_6d.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolULeaf
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_5e.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolumeDeepCongruenceOfFubini
import Definitions.hex_66.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTyp
import Theorems.hex_95.hex_45.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_typ_arith
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_1b.hex_5c.Thm_Formalism_L2_SG_LocVol_gAt_prime
import Theorems.hex_ec.hex_f7.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_sd_facts
import Theorems.hex_2f.hex_3f.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_volTAff_of
import Theorems.hex_3c.hex_be.Thm_Formalism_L2_SG_Pf_NcVal_VolUL_volTLocPres_of
import Theorems.hex_0d.hex_e5.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_annX_of
import Theorems.hex_fe.hex_f8.Thm_Formalism_L2_SG_Pf_NcVal_volTUOEq_of
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_0c.hex_8e.Thm_P2M_Formalism_L2_SG_Pf_NcVal_VolUL_volTProdU_of__72227fdc452f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution (hC : CondAll) (hψ : IsCharAF X.B.I.F ψ) (hs : IsStdChar ψ) (v : PlX X) (hv : TypAt X v)
    (hH : VolTHermCnt X.B.I.cm.sig ψ v (gAt X v) D.R.rS) (hT : VolTTFCong X u u' v) : VolUSteps X u u' ψ v := by
  obtain ⟨hg, hdv, hd⟩ := VolUT.typ_arith X v hv
  have hann : VolUL.AnnAt (E := X.B.I.E) ψ v := VolUTr.annX_of X ψ hC hψ hs v
  have hfin := X.B.I.cm.deg2
  have hg0 : gAt X v ≠ 0 := (gAt_prime X v).ne_zero
  exact ⟨VolUL.volTAff_of ψ v hψ hfin hann hd hg0 hg _, VolUL.volTLocPres_of ψ v hψ hfin hann hd _, hH, hT,
    volTUOEq_of v hdv hg0 _, VolUL.volTProdU_of' ψ v hψ hfin hann hd hg0 hg _,
    (VolUL.sd_facts ψ v hψ hfin hann hd _).2.2⟩
end Formalism.L2.SG.Pf.NcVal
