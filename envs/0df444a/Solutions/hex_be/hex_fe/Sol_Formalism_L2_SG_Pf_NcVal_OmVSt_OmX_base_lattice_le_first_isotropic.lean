-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.base_lattice_le_first_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:31.830737+00:00
-- url     : https://prove2.me/submissions/4f4546e9-188d-437f-9bac-8f48d58b31ed

import Mathlib
import Definitions.hex_08.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVZPrimHolds
import Definitions.hex_a0.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_BaseLatticeLeSecondIsotropic
import Theorems.hex_5d.hex_09.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_pm_iff
import Theorems.hex_eb.hex_78.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_pm_zero
import Theorems.hex_eb.hex_6f.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_hT_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution (hD : OmVDdLoc X) (v : PlX X) (a : Fin D.R.rS) :
    (VS D).L0 ≤ Pm X v (alp v D.R.rS a.castSucc) (X.eX a) := by
  rw [X.Lam_split]
  refine sup_le (sup_le ?_ ?_) ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨b, x, _, rfl⟩
    exact pm_zero X v _ _ _ (by rw [hT_smul_right, X.ee, mul_zero])
  · intro y hy
    exact pm_zero X v _ _ _ (X.Lb_perp y hy a).1
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨b, x, hx, rfl⟩
    refine (pm_iff X v _ _ _).2 ?_
    rw [hT_smul_right, X.ef]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, mul_one]; exact (hD v a).1 x hx
    · rw [if_neg hab, mul_zero, map_zero, map_zero, mul_zero]; exact Submodule.zero_mem _
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
