-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.offS_plc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:14.80653+00:00
-- url     : https://prove2.me/submissions/a9ddb2aa-e84b-49da-82f6-9b5e83a18cb3

import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_e4.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWA
import Theorems.hex_85.hex_d2.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compFin_plc_ne
import Theorems.hex_09.hex_83.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compFin_plc_self
import Theorems.hex_31.hex_8e.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compInf_plc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn Filter MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7} {S : Finset (Pl D)} {e : AE D} {a b : ℕ}
variable {r : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {Q : Matrix (Fin r) (Fin r) D.host.E}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution {v : Pl D} (hv : v ∉ S) {t : Fv D.host.F v ⊗[D.host.F] D.host.E}
    (ht : t ∈ intLoc D.host.F D.host.E v) : OffS S (plc D.host.E v t) := by
  refine ⟨fun w => compInf_plc w v t, fun w hw => compFin_plc_ne (by rintro rfl; exact hv hw) t, fun w _ => ?_⟩
  by_cases h : w = v
  · subst h; show compFin _ _ w _ ∈ _; rw [compFin_plc_self]; exact ht
  · show compFin _ _ w _ ∈ _; rw [compFin_plc_ne h]; exact zero_mem _
end PositivityTheory.Rg.Rsw.L.LFixW
