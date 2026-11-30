-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.hfin_exists_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:45:51.229265+00:00
-- url     : https://prove2.me/submissions/8cb2b7b7-6e98-4098-8508-8f66741db928

import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (γ : HFinIn (AF F) σ J) :
    ∃ g : GL (Fin M) E, Formalism.UG.bc (inclR (AF F)) g = ((γ : HR (AF F) σ J) : GL (Fin M) (AF F ⊗[F] E)) := by
  have h : ((γ : HR (AF F) σ J) : GL (Fin M) (AF F ⊗[F] E)) ∈
      (Formalism.UG.UJ (σ : E →+* E) J).map (Formalism.UG.bc (inclR (AF F))) := γ.2
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.1 h
  exact ⟨g, hg⟩
end Formalism.IndefR.Eqv.G5
