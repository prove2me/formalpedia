-- Prove2me | solution 2 for Formalism.UG.P.afsplit_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:34:52.120838+00:00
-- url     : https://prove2.me/submissions/e9b7cb45-ace6-4fea-827d-d575a5f6c008

import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_2d.hex_09.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
theorem solution (w : HeightOneSpectrum (𝓞 F)) : (1 : 𝔸) w = 1 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
