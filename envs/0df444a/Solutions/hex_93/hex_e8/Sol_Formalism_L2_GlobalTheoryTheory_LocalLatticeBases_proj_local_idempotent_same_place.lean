-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.proj_local_idempotent_same_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:08:40.538142+00:00
-- url     : https://prove2.me/submissions/460c020b-32fc-4a01-8907-f33a1c335ed5

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
import Theorems.hex_db.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_proj_local_extension_same_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution : prV (E := E) v (localIdempotent (E := E) v) = 1 := proj_local_extension_same_place v 1
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
