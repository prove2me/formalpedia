-- Prove2me | solution 1 for GlobalTheory.T.ebox_isClopen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:24:45.485042+00:00
-- url     : https://prove2.me/submissions/ead32210-227d-471a-a542-66f43044c073

import Mathlib
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_da.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopenStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a4.hex_fd.Thm_GlobalTheory_NormalCore_isClopen_ebox


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [Fintype D] (ϖ : kˣ) (C : Matrix A D k) (r : A → D → ℕ), IsClopen (ebox ϖ C r) := by
  first | exact @GlobalTheory.NormalCore.isClopen_ebox | exact GlobalTheory.NormalCore.isClopen_ebox | (intros; apply GlobalTheory.NormalCore.isClopen_ebox <;> assumption)
end _root_.GlobalTheory.T
