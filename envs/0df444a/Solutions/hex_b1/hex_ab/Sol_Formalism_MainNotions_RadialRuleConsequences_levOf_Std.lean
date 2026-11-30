-- Prove2me | solution 1 for Formalism.MainNotions.RadialRuleConsequences.levOf_Std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:54.396484+00:00
-- url     : https://prove2.me/submissions/4d6de91a-0034-4c4b-b834-e5767da546e6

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
theorem _root_.solution {k0 r : ℕ} (L : LocBessel (k0 + 1) r) (μsec : ℂ → Matrix (Fin (k0 + 1 + 1)) (Fin (k0 + 1 + 1)) ℂ)
    (h : IsSection (k0 + 1) r L.z L.z' μsec) : (levOf L μsec).Std := ⟨L.hz.1, L.hz'.1, L.hz.2, L.hz'.2, h⟩
end Formalism.MainNotions.RadialRuleConsequences
