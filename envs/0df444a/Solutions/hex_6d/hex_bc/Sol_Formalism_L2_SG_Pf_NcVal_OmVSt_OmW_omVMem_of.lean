-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.omVMem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:29.453629+00:00
-- url     : https://prove2.me/submissions/3c2c2321-1d64-4481-a386-53387f9dde3b

import Mathlib
import Definitions.hex_83.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_HRSmulERight
import Definitions.hex_8b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FrameVectorMemBaseLattice
import Theorems.hex_03.hex_a9.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_yTup_z_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
theorem _root_.solution (h : OmVMemEF X u') : OmVMem X u' := by
  intro v i
  by_cases hi : i = zi (D := D)
  · subst hi; exact yTup_z_mem X u' v
  · exact h v i hi
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
