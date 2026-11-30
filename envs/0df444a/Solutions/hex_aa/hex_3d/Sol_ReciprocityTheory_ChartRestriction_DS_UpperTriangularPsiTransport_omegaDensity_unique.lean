-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.omegaDensity_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:48.156628+00:00
-- url     : https://prove2.me/submissions/b11db9e4-eeec-4c84-849b-d9ef0e814bbc

import Definitions.hex_4b.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityMuCDtr
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Theorems.hex_ba.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularPsiTransport_isOmegaLeb_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.instTGUpqT
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.instBorelUpqT
namespace ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport
theorem _root_.solution {P Q : ℕ} {μ : Measure (Formalism.BasicNotions.UpqT P Q)} {c c' : ENNReal}
    (h : Formalism.BasicNotions.OmegaDensity μ c) (h' : Formalism.BasicNotions.OmegaDensity μ c') : c = c' := by
  obtain ⟨lam, hlam, hc⟩ := h
  obtain ⟨lam', hlam', hc'⟩ := h'
  obtain rfl : lam' = lam := isOmegaLeb_unique lam' lam hlam' hlam
  exact tendsto_nhds_unique hc hc'
end ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport
