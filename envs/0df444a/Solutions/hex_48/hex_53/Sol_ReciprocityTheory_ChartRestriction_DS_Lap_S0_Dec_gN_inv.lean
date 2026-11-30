-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.gN_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:50:50.414581+00:00
-- url     : https://prove2.me/submissions/b7e50af0-db1d-4e41-b0c0-dbb54ddf79ad

import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Theorems.hex_f8.hex_18.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_inv__0ebc42c0cea3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
theorem _root_.solution (k r : ℕ) (g : Mat k r) (hg : g ∈ UH (Hpk k r)) :
    Formalism.FourierDecayAlt.B.gN g⁻¹ = Formalism.FourierDecayAlt.B.gN g :=
  DecA.gN_inv' hg
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
