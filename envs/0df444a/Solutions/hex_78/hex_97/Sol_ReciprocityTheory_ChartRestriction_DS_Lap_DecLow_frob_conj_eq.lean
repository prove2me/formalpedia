-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.DecLow.frob_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:45:28.551242+00:00
-- url     : https://prove2.me/submissions/fb19b1e1-5800-4f60-95d2-0d8f162d56d8

import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_eb.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTop
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_68.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndep
import Definitions.hex_a1.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_DecLow
import Theorems.hex_5e.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_szt_gN_eq
import Theorems.hex_0b.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_szt_hs_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.DecLow
namespace ReciprocityTheory.ChartRestriction.DS.Lap.DecLow
theorem _root_.solution {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayleyU k r ε P)
    (g : Mat k r) : frob (P * g * P⁻¹) = Formalism.FourierDecayAlt.B.gN g := by
  rw [szt_gN_eq, ← szt_hs_conj hP g]
  rfl
end ReciprocityTheory.ChartRestriction.DS.Lap.DecLow
