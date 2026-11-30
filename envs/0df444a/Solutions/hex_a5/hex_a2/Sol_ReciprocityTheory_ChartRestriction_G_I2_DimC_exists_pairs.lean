-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.DimC.exists_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T13:29:36.290444+00:00
-- url     : https://prove2.me/submissions/24a05bf2-c310-426a-b660-6d53d4a7602d

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_02.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PerpSurj
import Definitions.hex_9f.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousRl
import Definitions.hex_02.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExistsPairs
import Theorems.hex_d1.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_Bz_apply
import Theorems.hex_c5.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_Bz_alt
import Theorems.hex_68.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_Bz_surj
import Theorems.hex_41.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_rank_lat
import Theorems.hex_5a.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimA_sympl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex Module
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.DimC
variable {ι : Type} [Fintype ι]
variable (Y : GT ι)
namespace ReciprocityTheory.ChartRestriction.G.I2.DimC
theorem _root_.solution : ∃ e f : Fin (Fintype.card ι) → EuclideanSpace ℂ ι,
    (∀ i, e i ∈ lat Y.b) ∧ (∀ j, f j ∈ lat Y.b) ∧ (∀ i j, (Hf (e i) (e j)).im = 0) ∧
    (∀ i j, (Hf (e i) (f j)).im = if i = j then 1 else 0) := by
  obtain ⟨k, hk, e, f, hee, hef⟩ := DimA.sympl _ (lat Y.b) rfl (Bz Y) (Bz_alt Y) (Bz_surj Y)
  rw [rank_lat] at hk
  obtain rfl : k = Fintype.card ι := by omega
  refine ⟨fun i => e i, fun j => f j, fun i => (e i).2, fun j => (f j).2, fun i j => ?_, fun i j => ?_⟩
  · rw [← Bz_apply, hee]; simp
  · rw [← Bz_apply, hef]; split_ifs <;> simp
end ReciprocityTheory.ChartRestriction.G.I2.DimC
