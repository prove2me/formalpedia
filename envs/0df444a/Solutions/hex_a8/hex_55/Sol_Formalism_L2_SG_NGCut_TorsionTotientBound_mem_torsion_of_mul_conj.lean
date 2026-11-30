-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.TorsionTotientBound.mem_torsion_of_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T10:17:43.194028+00:00
-- url     : https://prove2.me/submissions/15804c99-d1da-40e4-ac96-b253910ff405

import Mathlib
import Definitions.hex_e8.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TwoLeAbsNormPrime
import Definitions.hex_3a.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemTorsionOfMulConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.TorsionTotientBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace Formalism.L2.SG.NGCut.TorsionTotientBound
theorem _root_.solution (u : (𝓞 E)ˣ)
    (hu : ((u : 𝓞 E) : E) * IsCMField.complexConj E ((u : 𝓞 E) : E) = 1) : u ∈ Units.torsion E := by
  rw [Units.mem_torsion]
  intro w
  have h1 : w.embedding ((u : 𝓞 E) : E) *
      w.embedding (IsCMField.complexConj E ((u : 𝓞 E) : E)) = 1 := by
    rw [← map_mul, hu, map_one]
  rw [IsCMField.complexEmbedding_complexConj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖w.embedding ((u : 𝓞 E) : E)‖ ^ 2 = 1 := by exact_mod_cast h1
  have key : ‖w.embedding ((u : 𝓞 E) : E)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  exact (InfinitePlace.norm_embedding_eq w _).symm.trans key
end Formalism.L2.SG.NGCut.TorsionTotientBound
