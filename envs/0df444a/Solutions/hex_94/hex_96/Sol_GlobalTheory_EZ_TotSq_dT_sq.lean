-- Prove2me | solution 1 for GlobalTheory.EZ.TotSq.dT_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:50:45.105339+00:00
-- url     : https://prove2.me/submissions/cc965fba-0c1f-4bcf-ac69-8b0df556bb5a

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_60.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTCompDT
import Theorems.hex_4a.hex_9f.Thm_GlobalTheory_EZ_TotSq_dT_comp_dT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.TotSq
namespace GlobalTheory.EZ.TotSq
theorem _root_.solution (a b c d : ℕ) (_h : c + d + 2 = a + b) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (c + d + 1), dT a b x.1 x.2 ≫ dT x.1 x.2 c d = 0 :=
  dT_comp_dT a b c d (c + d) rfl
end GlobalTheory.EZ.TotSq
