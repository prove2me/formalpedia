-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.ScaleExists.trueScale_isScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:34.264763+00:00
-- url     : https://prove2.me/submissions/097fe31e-389f-41f4-8de2-480d742e4206

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueScaleIsScale
import Theorems.hex_35.hex_12.Thm_GlobalTheory_Mem_Vol_Scale_cdScaleIs_trueScale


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol GlobalTheory.Mem.Vol.ScaleExists
namespace GlobalTheory.Mem.Vol.ScaleExists
theorem _root_.solution : ∀ cd : CDHaar, CdScaleIs cd (trueScale cd) :=
  GlobalTheory.Mem.Vol.Scale.cdScaleIs_trueScale
end GlobalTheory.Mem.Vol.ScaleExists
