-- Prove2me | solution 1 for GlobalTheory.EZ.Cone.cone_bop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:16.755955+00:00
-- url     : https://prove2.me/submissions/db1078a6-37cb-415d-8bb6-efdaccb0e7c7

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitSectionAvoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Cone
local notation "Δ" n => SimplexCategory.mk n
namespace GlobalTheory.EZ.Cone
theorem _root_.solution {a b n : ℕ} (α : (Δ n) ⟶ (Δ a)) (β : (Δ n) ⟶ (Δ b)) :
    cone a b n (bop α β) = bop (cv α) (cv β) := by
  exact Finsupp.mapDomain_single
end GlobalTheory.EZ.Cone
