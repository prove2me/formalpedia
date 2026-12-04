-- Prove2me | solution 1 for GlobalTheory.Formalism.L2.Col.QDat.empty_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:37.8622+00:00
-- url     : https://prove2.me/submissions/4942e08c-4bae-494f-9452-329e4bf3647e

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits
namespace GlobalTheory.Formalism.L2.Col
namespace QDat
theorem _root_.solution (X : Fields) (Pr : Primes X) : (QDat.empty X).Ok ∧ (QDat.empty X).Off Pr :=
  ⟨⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun P => absurd P.2 (Finset.notMem_empty _)⟩,
    fun _ h => absurd h (Finset.notMem_empty _)⟩
end QDat
end GlobalTheory.Formalism.L2.Col
