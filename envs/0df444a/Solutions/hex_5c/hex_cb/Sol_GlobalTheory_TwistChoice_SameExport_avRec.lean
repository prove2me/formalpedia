-- Prove2me | solution 1 for GlobalTheory.TwistChoice.SameExport.avRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:19:40.172163+00:00
-- url     : https://prove2.me/submissions/5ebc76fe-6203-4a3d-8507-72b047c9ba6b

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Theorems.hex_4c.hex_c2.Thm_GlobalTheory_TwistChoice_heq_places
import Theorems.hex_47.hex_a9.Thm_Formalism_MainNotions_mem_avRec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
namespace GlobalTheory.TwistChoice
namespace SameExport
theorem _root_.solution {D D' : D7} (h : SameExport D D') : HEq (AvRec D) (AvRec D') :=
  heq_places h.gal.R h.gal.host mem_avRec (by rw [h.av]; exact mem_avRec)
end SameExport
end GlobalTheory.TwistChoice
