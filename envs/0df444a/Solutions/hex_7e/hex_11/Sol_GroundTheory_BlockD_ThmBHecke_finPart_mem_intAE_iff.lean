-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.finPart_mem_intAE_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:44.707804+00:00
-- url     : https://prove2.me/submissions/d26d9c2f-16b9-419d-82b3-3611a3250cd4

import Mathlib
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Theorems.hex_42.hex_1c.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_snd
import Theorems.hex_56.hex_1c.Thm_GroundTheory_BlockD_ThmBHecke_mem_intAE_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution (z : AE F E) :
    finPart F E z ∈ intAE F E ↔ ∀ w, (adeleEquiv F E z).2 w ∈ w.adicCompletionIntegers E := by
  rw [mem_intAE_iff, ← adeleEquiv_snd]
  rfl
end GroundTheory.BlockD.ThmBHecke
