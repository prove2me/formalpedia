-- Prove2me | solution 1 for BookProof.ChapterA.inf_JY_isSubsystem
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T00:25:49.497984+00:00
-- url     : https://prove2.me/submissions/0860cd38-54ef-4caa-b203-86e546f46e65

-- Generated from ChapterA1e.lean — solution of BookProof.ChapterA.inf_JY_isSubsystem
import Mathlib
import Definitions.hex_1e.hex_5a.Def_ChapterA1e
import Theorems.hex_bc.hex_fa.Thm_BookProof_ChapterA_JY_isClosed
import Theorems.hex_d6.hex_96.Thm_BookProof_ChapterA_JY_isSubsystem
import Definitions.hex_79.hex_42.Def_ChapterA
open BookProof.ChapterA



open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace


attribute [local instance] InnerProductSpace.rclikeToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

set_option maxHeartbeats 1000000 in
theorem solution (M : System ℂ V) {Y : Submodule ℝ V}
    (hY : (rxSystem M).IsSubsystem Y) : (rxSystem M).IsSubsystem (Y ⊓ JY Y) := by

  refine ⟨ ?_, ?_ ⟩;
  · exact IsClosed.inter hY.1 ( JY_isClosed hY.1 );
  · exact fun m hm w hw => ⟨ hY.2 m hm w hw.1, JY_isSubsystem M hY |>.2 m hm w hw.2 ⟩
