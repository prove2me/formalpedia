-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.genU_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:12:56.595417+00:00
-- url     : https://prove2.me/submissions/ad8d3978-e23f-4a44-b5ac-ca0f0d6cecee

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_6d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
theorem _root_.solution (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (q : GenIx r) :
    genU Ω r q.1 q.2.1.1 q.2.1.2 =
      algebraMap (MvPolynomial (GenIx r) Ω) (GenField Ω r) (MvPolynomial.X q) := by
  obtain ⟨s, ⟨⟨l, k⟩, h⟩⟩ := q
  exact dif_pos h
end GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
