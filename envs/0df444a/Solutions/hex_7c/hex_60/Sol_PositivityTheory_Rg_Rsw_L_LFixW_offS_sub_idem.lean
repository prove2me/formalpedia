-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.offS_sub_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:37.978344+00:00
-- url     : https://prove2.me/submissions/4bd65012-a7ed-42ac-be0c-6589ce70e12c

import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_e4.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWA
import Theorems.hex_b1.hex_d9.Thm_PositivityTheory_Rg_Rsw_L_LFixW_idem_in
import Theorems.hex_c0.hex_41.Thm_PositivityTheory_Rg_Rsw_L_LFixW_idem_out
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution (he : IsIdem S e) {x : AE D} (hx : IntS S x) : OffS S (x - e * x) := by
  refine ⟨fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [RingHom.map_sub, RingHom.map_mul, he.1 w, one_mul, sub_self]
  · rw [RingHom.map_sub, RingHom.map_mul, idem_in he hv, one_mul, sub_self]
  · have h := hx v hv
    rw [RingHom.map_sub, RingHom.map_mul, idem_out he hv, zero_mul, sub_zero]
    exact h
end PositivityTheory.Rg.Rsw.L.LFixW
