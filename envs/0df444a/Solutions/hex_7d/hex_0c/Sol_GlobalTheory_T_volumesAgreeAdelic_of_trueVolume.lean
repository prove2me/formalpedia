-- Prove2me | solution 1 for GlobalTheory.T.volumesAgreeAdelic_of_trueVolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:49.915921+00:00
-- url     : https://prove2.me/submissions/cdf5ecf2-f608-4fd4-90a1-ef68d3433bf6

import Mathlib
import Definitions.hex_69.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolume
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
import Theorems.hex_bc.hex_e1.Thm_GlobalTheory_Mem_Vol_volTieG_of_trueVol
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, letI := D.host.cmStar; (∀ W, D.vol W = trueVol D.sp.cm (Formalism.BasicNotions.TH.tauE D) D.cd W) → Formalism.L2.Theta.VolTieG D := by
  first | exact @GlobalTheory.Mem.Vol.volTieG_of_trueVol | exact GlobalTheory.Mem.Vol.volTieG_of_trueVol | (intros; apply GlobalTheory.Mem.Vol.volTieG_of_trueVol <;> assumption)
end _root_.GlobalTheory.T
