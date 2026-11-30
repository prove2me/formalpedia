-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.Cg.nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:25.240036+00:00
-- url     : https://prove2.me/submissions/1c1f6857-6645-4a9f-a491-231f279cab8c

import Definitions.hex_8a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_VS_UImg_pow
import Theorems.hex_0a.hex_50.Thm_Formalism_BaseCaseIdentities_HasWtG_pow
import Theorems.hex_70.hex_f1.Thm_Formalism_BaseCaseIdentities_HasWt_pow
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_6d.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_EqOn_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_66.hex_97.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_smul
import Theorems.hex_05.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_nsmul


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
theorem _root_.solution {f g : MvPowerSeries τ C} (h : Cg V A f g) (k : ℕ) : Cg V A ((k : C) • f) ((k : C) • g) :=
  ⟨VP.cc_smul _ h.1, VP.cc_smul _ h.2.1, by
    rw [← smul_sub, VP.exp_nsmul (by rw [map_sub, h.1, h.2.1, sub_zero])]
    exact UImg.pow hA h.2.2 k⟩
end Cg
end Formalism.L2.FormalSeriesBounds.VS
