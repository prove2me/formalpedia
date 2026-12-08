-- Prove2me | solution 1 for GlobalTheory.HCKTypes.Vsp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:01:08.256713+00:00
-- url     : https://prove2.me/submissions/be7a3e80-ea87-45f2-b4ff-21c95973b1bd

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.HCKTypes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (W : Submodule ℂ (Kinf E a → ℂ))
namespace GlobalTheory.HCKTypes
theorem _root_.solution : Vsp W ≤ W := Submodule.span_le.2 fun _ ⟨_, hφ, g, e⟩ => e ▸ hφ g
end GlobalTheory.HCKTypes
