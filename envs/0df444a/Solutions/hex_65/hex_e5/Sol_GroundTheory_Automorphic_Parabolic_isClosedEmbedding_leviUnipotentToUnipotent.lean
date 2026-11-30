-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isClosedEmbedding_leviUnipotentToUnipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:45.640721+00:00
-- url     : https://prove2.me/submissions/148882cc-41ed-4236-8148-cc05b9927ee1

import Mathlib
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Theorems.hex_8b.hex_60.Thm_GroundTheory_Automorphic_Parabolic_isClosed_unipotentRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution :
    IsClosedEmbedding (leviUnipotentToUnipotent F n β γ) := by
  have hN : IsClosedEmbedding
      (Subtype.val : unipotentRadical F n γ → GL (Fin n) F) :=
    isClosed_unipotentRadical.isClosedEmbedding_subtypeVal
  exact (hN.of_comp_iff).1 isClosedEmbedding_leviUnipotent
end GroundTheory.Automorphic.Parabolic
