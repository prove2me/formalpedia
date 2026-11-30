-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.log_height_family_of_gap_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:49:59.674312+00:00
-- url     : https://prove2.me/submissions/35908016-ef18-4065-89c9-1146143a724c

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_87.hex_e7.Thm_Formalism_MainNotions_GlobalTheoryTheory_m_large
import Theorems.hex_55.hex_f4.Thm_Formalism_MainNotions_ShortIntervalPrimes_log_height_family_of_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C0 : ℝ) (h : StandardLattice.PartFiveFamilyBounds Fm)
    (hB : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      ∃ (Δ : ℝ) (w : ℕ → (Fm.D x i).what₂.Tau → ℝ), StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ w) :
    ShortIntervalPrimes.proportionalityInputFamily Fm :=
  ShortIntervalPrimes.log_height_family_of_data Fm C0 h hB (m_large Fm)
end _root_.Formalism.MainNotions.ShortIntervalPrimes
end Formalism.MainNotions.GlobalTheoryTheory
