-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.standard_datum_of_level_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:20.865455+00:00
-- url     : https://prove2.me/submissions/aaf5868d-9238-487e-83bd-a5998375e779

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_a5.hex_cd.Thm_Formalism_MainNotions_S_Inh_big_cell_section_negative_vector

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) {k0 : ℕ} (hk : k0 + 1 = D.R.k) (L : LocBessel (k0 + 1) D.R.rS) (I : Set ℝ)
    (hε : ∀ i, L.ε i = epsSH D.R (Fin.cast (by rw [hk]) i)) (hc : L.c = cStd)
    (hz : L.z = negativeBasisVector k0 D.R.rS) (hz' : L.z' = negativeBasisVector k0 D.R.rS) (hI : Formalism.MainNotions.S.IsCutS L.u L.u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace L.u ρ ∧ Interlace L.u' ρ) : UnitaryLevelOperators.Std D hk L (bigCellSectionMatrix k0) I :=
  ⟨hε, hc, by rw [hz, hz']; exact big_cell_section_negative_vector k0 D.R.rS, hI, hρ⟩
end Formalism.MainNotions.S.Inh
