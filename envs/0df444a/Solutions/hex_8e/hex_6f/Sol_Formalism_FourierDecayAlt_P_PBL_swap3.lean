-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.swap3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:28.647964+00:00
-- url     : https://prove2.me/submissions/f8ad54b3-ce45-4266-b729-1c84dfa46a11

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {α N : Type} [Fintype N] (Y : Finset α) (f : N → α → α → ℂ) :
    ∑ p ∈ Y, ∑ q ∈ Y, ∑ n, f n p q = ∑ n, ∑ p ∈ Y, ∑ q ∈ Y, f n p q := by
  calc ∑ p ∈ Y, ∑ q ∈ Y, ∑ n, f n p q = ∑ p ∈ Y, ∑ n, ∑ q ∈ Y, f n p q :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ n, ∑ p ∈ Y, ∑ q ∈ Y, f n p q := Finset.sum_comm
end Formalism.FourierDecayAlt.P.PBL
