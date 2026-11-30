-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.coeff_sy_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:49:47.659774+00:00
-- url     : https://prove2.me/submissions/67e78380-c06a-4c8f-8048-966fe122d5fd

import Mathlib
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_CoeffSyGauge
import Theorems.hex_24.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_ev_swap__ca766616f6db
import Theorems.hex_87.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_expS_two
import Theorems.hex_12.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_swap_sub_low
import Theorems.hex_d8.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gaugeBilinearTerm_eq_neg_double_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution (B : FB R d O) (h : PS k 2 d) (hc : B.IsCanonGauge k h) (i j : Fin d) :
    algebraMap R k (coeff (Finsupp.single ((0 : Fin 2), i) 1 + Finsupp.single ((1 : Fin 2), j) 1) B.sy) = sg1 k h j i - sg1 k h i j := by
  have e₁ := congrArg (coeff (Finsupp.single ((0 : Fin 2), i) 1 + Finsupp.single ((1 : Fin 2), j) 1)) hc.sy
  rw [coeff_expS_two _ (coeff_swap_sub_low h hc.ax0 hc.ax1) _ (by simp)] at e₁
  rw [map_sub, coeff_ev_swap', Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single] at e₁
  have s₁ : (swE d) ((0 : Fin 2), i) = ((1 : Fin 2), i) := rfl
  have s₂ : (swE d) ((1 : Fin 2), j) = ((0 : Fin 2), j) := rfl
  rw [s₁, s₂, add_comm (Finsupp.single ((1 : Fin 2), i) 1)] at e₁
  rw [gaugeBilinearTerm_eq_neg_double_sum, gaugeBilinearTerm_eq_neg_double_sum, ← coeff_map, e₁]
  ring
end GlobalTheory.CompanionTheory.Ar.Conj
