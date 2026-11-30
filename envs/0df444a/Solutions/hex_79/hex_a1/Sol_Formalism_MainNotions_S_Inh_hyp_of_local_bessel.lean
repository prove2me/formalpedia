-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyp_of_local_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:32.449535+00:00
-- url     : https://prove2.me/submissions/2da5482c-6d00-444c-9fd8-5e33f41ff1ff

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_dc.hex_3f.Thm_Formalism_MainNotions_S_Inh_big_cell_section_of_local_bessel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {k0 r : ℕ} (L : LocBessel (k0 + 1) r) (I : Set ℝ) (hint : ∀ i, ∃ m : ℤ, L.u i - L.u' i = m)
    (hI : Formalism.MainNotions.S.IsCutS L.u L.u' I) (hρ : ∃ ρ : Fin k0 → ℝ, Interlace L.u ρ ∧ Interlace L.u' ρ) :
    ∃ μsec, HypC (UnitaryLevelOperators.levOf L μsec) L.u L.u' I := by
  obtain ⟨μ, hμ⟩ := big_cell_section_of_local_bessel L
  exact ⟨μ, ⟨L.hz.1, L.hz'.1, L.hz.2, L.hz'.2, hμ⟩, ⟨L.hπ, L.hπ', hint⟩, hI, hρ⟩
end Formalism.MainNotions.S.Inh
