-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolUT.typ_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:25.903877+00:00
-- url     : https://prove2.me/submissions/5f67914a-7a65-43bd-8c56-761cc5331b5e

import Mathlib
import Definitions.hex_95.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUArith
import Definitions.hex_6d.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolULeaf
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_5e.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolumeDeepCongruenceOfFubini
import Definitions.hex_66.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTyp
import Theorems.hex_1f.hex_1d.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_val_dV
import Theorems.hex_0c.hex_ad.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_absV_of_val_one
import Theorems.hex_09.hex_ca.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_absV_g
import Theorems.hex_a7.hex_e8.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_gAt_mem
import Theorems.hex_f4.hex_c0.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_gAt_split
import Theorems.hex_1b.hex_5c.Thm_Formalism_L2_SG_LocVol_gAt_prime
import Theorems.hex_cc.hex_50.Thm_Formalism_L2_SG_Pf_NcVal_VolUAr_arith_of_loc
import Theorems.hex_85.hex_1c.Thm_Formalism_L2_SG_Pf_NcVal_VolUAr_locDeg_one_below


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
open Formalism.L2.SG.Pf.NcVal.VolUT
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcVal.VolUT
theorem _root_.solution (v : PlX X) (hv : TypAt X v) :
    absV v (gAt X v : Fv X.B.I.F v) = (gAt X v : ℝ)⁻¹ ∧ Valued.v (dV v) = 1 ∧ absV v (dV v) = 1 := by
  haveI : Fact (gAt X v).Prime := ⟨gAt_prime X v⟩
  have hmem := gAt_mem X v hv
  obtain ⟨he, hf⟩ := VolUAr.locDeg_one_below (F := X.B.I.F) (E := X.B.I.E) (gAt X v) (gAt_split X v) v hmem
  obtain ⟨hc, hn⟩ := VolUAr.arith_of_loc (gAt X v) v hmem he hf
  have hun : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (Algebra.isUnramifiedAt_iff_of_isDedekindDomain (R := ℤ) (S := 𝓞 X.B.I.F) (p := v.asIdeal)).2 he
  have hnd : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 X.B.I.F) := not_dvd_differentIdeal_iff.mpr hun
  rw [Ideal.dvd_iff_le] at hnd
  have hval := val_dV v hnd
  exact ⟨absV_g v (gAt X v) hc hmem hn, hval, absV_of_val_one v hval⟩
end Formalism.L2.SG.Pf.NcVal.VolUT
