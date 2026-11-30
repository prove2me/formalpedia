-- Prove2me | solution 1 for GlobalTheory.ArtinFix.le_ker_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:03.278395+00:00
-- url     : https://prove2.me/submissions/19adc97a-f44c-4225-8db0-4d89b764a0ac

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_a1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemClosureOfFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.ArtinFix
variable {K G : Type} [Field K] [Group G] (ρ : G →* RingAut K)
variable (Δ : Subgroup G)
namespace GlobalTheory.ArtinFix
theorem _root_.solution [Δ.Normal] : Δ ≤ (restr ρ Δ).ker := by
  intro δ hδ
  rw [MonoidHom.mem_ker]
  ext x
  exact x.2 δ hδ
end GlobalTheory.ArtinFix
