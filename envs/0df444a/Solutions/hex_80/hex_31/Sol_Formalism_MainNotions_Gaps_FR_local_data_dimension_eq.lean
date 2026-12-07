-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FR.local_data_dimension_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:38.247059+00:00
-- url     : https://prove2.me/submissions/0ee2fb38-791e-4622-b126-8c200a423eb7

import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FR
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂.NZ
variable {R : Ranks} (H : Host R) {W : Type} (hcW : W → Tau2 R → HCParam R) (K : W → ClsPkg) (T : W → ℕ)
  (rOf : W → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : W → ℕ → Set ↥(R.Psi)) (n : ℕ)
namespace Formalism.MainNotions.Gaps.FR
theorem _root_.solution : ∀ u w h, (localDataAtPlace H hcW K T rOf eOf bs n u w h).d = Fintype.card ((K u).cls 0) * n := fun _ _ _ => by
  classical
  rw [localDataAtPlace, gatNZ_d, Fintype.card_prod, Fintype.card_fin]
end Formalism.MainNotions.Gaps.FR
