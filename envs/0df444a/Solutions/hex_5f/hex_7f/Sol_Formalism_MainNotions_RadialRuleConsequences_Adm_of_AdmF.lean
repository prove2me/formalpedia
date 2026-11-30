-- Prove2me | solution 1 for Formalism.MainNotions.RadialRuleConsequences.Adm_of_AdmF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:44.753164+00:00
-- url     : https://prove2.me/submissions/8364a825-8d45-423e-a025-d2c66895cb74

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.RadialRuleConsequences
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) {CB Co Cd Cv C1 C2 Cs c C₁ : ℝ}
    (hA : AdmF Fm CB Co Cd Cv C1 C2 Cs c C₁) (x : ℝ) (i : Fm.Ix x) : admitted (Fm.D x i) CB Co Cd Cv C1 C2 Cs c C₁ :=
  ⟨hA.1 x i, hA.2.1 x i, hA.2.2.1 x i, hA.2.2.2.1 x i, hA.2.2.2.2.1 x i, hA.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.1 x i,
    hA.2.2.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.2.2.2.2.1 x i,
    hA.2.2.2.2.2.2.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.2.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x i,
    hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x i,
    hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x i, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x i⟩
end Formalism.MainNotions.RadialRuleConsequences
