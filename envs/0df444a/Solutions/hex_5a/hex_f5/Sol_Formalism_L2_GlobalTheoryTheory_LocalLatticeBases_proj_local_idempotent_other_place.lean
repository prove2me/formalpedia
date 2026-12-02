-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.proj_local_idempotent_other_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:17:16.890677+00:00
-- url     : https://prove2.me/submissions/78b1406d-a828-478e-af46-b92eb0c093ee

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
import Theorems.hex_a5.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_proj_local_extension_other_place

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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) (h : w ≠ v) : prV (E := E) w (localIdempotent (E := E) v) = 0 := proj_local_extension_other_place v w h 1
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
