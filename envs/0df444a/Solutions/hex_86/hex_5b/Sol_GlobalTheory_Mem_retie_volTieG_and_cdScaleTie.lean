-- Prove2me | solution 1 for GlobalTheory.Mem.retie_volTieG_and_cdScaleTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:19:01.450376+00:00
-- url     : https://prove2.me/submissions/627f452a-a434-4f64-906a-8cefdc580a1b

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScale
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
import Definitions.hex_c5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RetieVolTieGAndCdScaleTie
import Theorems.hex_af.hex_31.Thm_GlobalTheory_Mem_Vol_ScaleExists_trueScale_isScale
import Theorems.hex_5e.hex_c4.Thm_GlobalTheory_Mem_Vol_cdScaleTie_iff
import Theorems.hex_7d.hex_0c.Thm_GlobalTheory_T_volumesAgreeAdelic_of_trueVolume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.Mem.Vol GlobalTheory.Mem.Per
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution :
    ∀ D : D7, Formalism.L2.Theta.VolTieG (retie D) ∧ cdScaleTie (retie D) := by
  intro D
  refine ⟨GlobalTheory.T.volumesAgreeAdelic_of_trueVolume (retie D) (fun _ => rfl), ?_⟩
  rw [cdScaleTie_iff]
  exact GlobalTheory.Mem.Vol.ScaleExists.trueScale_isScale D.cd
end GlobalTheory.Mem
