-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.span_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:57:00.83259+00:00
-- url     : https://prove2.me/submissions/cc3a6b8e-26f8-4b24-a4ce-11730e91a0ee

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_5e.hex_28.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_exceptional_ideal_le_span_pos_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution (S : Finset (Fin d)) (q : Prop) {x : R0 K n d S} (hx : x ∈ I0 n K S) :
    x ∈ Submodule.span K (MonS K n S q) :=
  Submodule.span_mono (by rintro _ ⟨g, hg, h1, e⟩; exact ⟨g, hg, fun _ => h1, e⟩) (exceptional_ideal_le_span_pos_degree S x hx)
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
