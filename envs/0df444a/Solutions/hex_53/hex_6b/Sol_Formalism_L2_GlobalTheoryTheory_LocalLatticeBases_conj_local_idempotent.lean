-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.conj_local_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:48:18.315059+00:00
-- url     : https://prove2.me/submissions/1711f50a-61e4-4ab0-afd1-b4eeb1daccfd

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
import Theorems.hex_e4.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_extension_conj_comm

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
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution : sigR σ (FiniteAdeleRing (𝓞 F) F) (localIdempotent (E := E) v) = localIdempotent (E := E) v := by
  rw [localIdempotent, local_extension_conj_comm, map_one]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
