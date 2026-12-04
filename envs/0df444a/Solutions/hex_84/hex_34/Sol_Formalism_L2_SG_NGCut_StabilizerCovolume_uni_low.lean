-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.StabilizerCovolume.uni_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:01.184761+00:00
-- url     : https://prove2.me/submissions/5f90f69e-61f6-437d-b83d-c51457e5a9fd

import Mathlib
import Definitions.hex_c2.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOneCOf
import Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UniInjective
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.NGCut.SplitEmbedding
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.StabilizerCovolume
variable {P : Type} [Fintype P] (ht : P → ℕ)
namespace Formalism.L2.SG.NGCut.StabilizerCovolume
theorem _root_.solution {A : (P → ℂ) →ₗ[ℂ] (P → ℂ)} (hA : IsUni ht A) :
    ∀ n (x x' : P → ℂ), (∀ q, ht q < n → x q = x' q) → ∀ q, ht q < n → A x q = A x' q := by
  intro n x x' h q hq
  have h1 := hA x x' q (fun r hr => h r (lt_trans hr hq))
  rw [h q hq] at h1
  exact sub_left_injective h1
end Formalism.L2.SG.NGCut.StabilizerCovolume
