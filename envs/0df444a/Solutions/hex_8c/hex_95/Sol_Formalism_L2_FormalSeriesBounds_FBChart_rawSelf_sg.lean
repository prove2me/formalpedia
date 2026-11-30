-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FBChart.rawSelf_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:10.227325+00:00
-- url     : https://prove2.me/submissions/bebe6003-b1fe-43bb-90ff-98cf564fab72

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Theorems.hex_5d.hex_a9.Thm_Formalism_L2_FormalSeriesBounds_coeff_inCol_sg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd)
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds
namespace FBChart
theorem _root_.solution (v : Fin 2 × Fin dd → C) :
    (Y.rawSelf p).sg v = ∑ c, inCol c (Y.rawCol.sg fun i => v (c, i)) := by
  ext μ
  rw [map_sum]
  simp only [coeff_inCol_sg, Finset.sum_neg_distrib]
  show -∑ x, v x * MvPowerSeries.coeff (μ.mapDomain (fun x : Fin 2 × Fin dd => ((0 : Fin 2), x)) +
      Finsupp.single ((1 : Fin 2), x) 1) (∑ col, hCol col Y.h) = _
  congr 1
  simp only [map_sum, Finset.mul_sum]
  exact Finset.sum_comm
end FBChart
end Formalism.L2.FormalSeriesBounds
