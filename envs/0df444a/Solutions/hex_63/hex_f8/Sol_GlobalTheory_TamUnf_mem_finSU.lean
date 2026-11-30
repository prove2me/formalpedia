-- Prove2me | solution 1 for GlobalTheory.TamUnf.mem_finSU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:49:53.690749+00:00
-- url     : https://prove2.me/submissions/1d2e3561-f1ee-4a54-85dc-83645de67eb3

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField MeasureTheory
open scoped TensorProduct ENNReal Pointwise
open GlobalTheory GlobalTheory.TamUnf
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.TamUnf
theorem _root_.solution {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
    {k : HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) σ J} :
    k ∈ finSU σ J ↔ ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) σ J k : GL (Fin M) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)) :
      Matrix (Fin M) (Fin M) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)).det = 1 := by
  show Matrix.GeneralLinearGroup.det ((HR (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) σ J).subtype k) = 1 ↔ _
  rw [Units.ext_iff]
  rfl
end GlobalTheory.TamUnf
