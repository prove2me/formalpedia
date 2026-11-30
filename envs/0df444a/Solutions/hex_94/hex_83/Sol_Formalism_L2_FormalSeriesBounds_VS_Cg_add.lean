-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.Cg.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:41:24.309967+00:00
-- url     : https://prove2.me/submissions/506d6f01-e5c1-4579-9e65-3d8fd0c958a2

import Definitions.hex_8a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Theorems.hex_84.hex_17.Thm_Formalism_L2_FormalSeriesBounds_VS_UImg_mul
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_1b.hex_11.Thm_Formalism_L2_FormalSeriesBounds_IsIU_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_35.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_add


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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {σ τ : Type} [Finite σ]
variable {A : σ → MvPowerSeries τ C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
include hA
namespace Formalism.L2.FormalSeriesBounds.VS
namespace Cg
theorem _root_.solution {f g f' g' : MvPowerSeries τ C} (h : Cg V A f g) (h' : Cg V A f' g') : Cg V A (f + f') (g + g') :=
  ⟨by rw [map_add, h.1, h'.1, add_zero], by rw [map_add, h.2.1, h'.2.1, add_zero], by
    have := UImg.mul hA h.2.2 h'.2.2
    rw [← VP.exp_add (by rw [map_sub, h.1, h.2.1, sub_zero]) (by rw [map_sub, h'.1, h'.2.1, sub_zero])] at this
    rwa [show f - g + (f' - g') = f + f' - (g + g') by ring] at this⟩
end Cg
end Formalism.L2.FormalSeriesBounds.VS
