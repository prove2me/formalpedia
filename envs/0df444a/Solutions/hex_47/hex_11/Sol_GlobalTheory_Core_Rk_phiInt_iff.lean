-- Prove2me | solution 1 for GlobalTheory.Core.Rk.phiInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:50.545023+00:00
-- url     : https://prove2.me/submissions/20441ed2-b47a-4f03-b7f5-efad6781506e

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_48.hex_1b.Thm_GlobalTheory_Core_Rk_isPhi_Phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
theorem _root_.solution (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) :
    PhiInt D Am u N ↔ PhiRat D Am u ∧ ∀ x ∈ N, ∀ z ∈ (Mt D Am).L, ∃ a : 𝓞 D.what₂.LL,
      D.what₂.embLL (a : D.what₂.LL) = D.what₂.perCol u D.what₂.mu0 (D.jN u x) (Am.jAmb D.what₂.mu0 z) := by
  refine and_congr_right fun h => ?_
  refine forall₂_congr fun x _ => forall₂_congr fun z _ => exists_congr fun a => ?_
  rw [← isPhi_Phi D Am u h x z]
  exact (D.what₂.embLL.injective.eq_iff).symm
end GlobalTheory.Core.Rk
