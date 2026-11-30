-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.volTieG_of_trueVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:48:32.444251+00:00
-- url     : https://prove2.me/submissions/cd1cfaff-a573-4ad9-9e65-3db7621777e2

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_a8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryAdelicQuotientVolumeIsVolumeStatement
import Definitions.hex_69.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolume
import Theorems.hex_7b.hex_58.Thm_GlobalTheory_Mem_Vol_isCMFam_host
import Theorems.hex_f4.hex_ad.Thm_GlobalTheory_Mem_Vol_volTieG_iff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fd.hex_a0.Thm_GlobalTheory_T_unitaryAdelicQuotientVolume_is_volume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol
namespace GlobalTheory.Mem.Vol
theorem _root_.solution : ∀ D : D7, letI := D.host.cmStar;
    (∀ W, D.vol W = trueVol D.sp.cm (Formalism.BasicNotions.TH.tauE D) D.cd W) → Formalism.L2.Theta.VolTieG D := by
  intro D
  letI := D.host.cmStar
  intro h
  rw [volTieG_iff]
  intro W hW
  rw [h W]
  exact GlobalTheory.T.unitaryAdelicQuotientVolume_is_volume _ _ D.sp.cm _ _ D.cd W (isCMFam_host _ D.host _ D.eTau) hW
end GlobalTheory.Mem.Vol
