-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Sq.mem_gGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:34.175736+00:00
-- url     : https://prove2.me/submissions/f74f7d0a-7611-4a75-ac80-6a66763e8445

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.Sq
theorem _root_.solution {Λ₁ Λ₂ Λ₃ A' : AddSubgroup V} {p : V} :
    p ∈ gGrp Λ₁ Λ₂ Λ₃ A' ↔ p ∈ Λ₃ ∧ p ∈ A' ∧ ∃ r, r ∈ Λ₂ ∧ r ∈ A' ∧ p + r ∈ Λ₁ := Iff.rfl
end Formalism.L2.PairingIndexBounds.Eq.Sq
