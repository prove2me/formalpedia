-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.unitSelf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:24:02.834526+00:00
-- url     : https://prove2.me/submissions/7f1a5b3c-b559-405b-b3b6-30dd198b4376

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_b7.hex_47.Thm_Formalism_L2_FormalSeriesBounds_VS_exp_sum
import Theorems.hex_69.hex_08.Thm_Formalism_L2_FormalSeriesBounds_VS_main_cg
import Theorems.hex_a6.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_VS_pullback_exp_column
import Theorems.hex_ae.hex_03.Thm_Formalism_L2_FormalSeriesBounds_VS_toAllS_hRow
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_3d.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_EqOn_refl
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_21.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_two_var_prod
import Theorems.hex_5d.hex_93.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_nsmul
import Theorems.hex_ba.hex_2a.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_refl
import Theorems.hex_ff.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_unit
import Theorems.hex_9f.hex_82.Thm_Formalism_L2_FormalSeriesBounds_VS_cc_HK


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
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
    [NeZero d] {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
    (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o)) (hG : ∀ o, GmPackSt Y (p o)) : UnitSelfSt Y p := by
  intro hs
  choose γ γ' hγ using hG
  have hA := VS.cc_AA Y p
  have hk := VS.Cg.nsmul hA (VS.main_cg hs hγ) Y.k
  obtain ⟨U, hU, hE⟩ := VS.Cg.unit hA hk
  refine ⟨U, hU.1, hU.2, ?_⟩
  have hL : pull2 Y p (∏ col : Fin 2, ev (n := 2) ![pt C dd col] (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0))) =
      mvExp ((Y.k : C) • ∑ col : Fin 2,
        VS.HK Y p (VS.kCol Y p col) (VS.lamAct Y p Y.w0 * VS.kCol Y p col)) := by
    rw [VP.pullback_two_var_prod]
    simp only [VS.pullback_exp_column]
    rw [Finset.smul_sum, VS.exp_sum]
    intro col _
    exact (VS.Cg.nsmul hA (VS.Cg.refl (V := V) hA (VS.cc_HK Y p _ _)) Y.k).1
  have hR : ∏ o, toAllS (I := IS I0) o (mvExp (Y.rawSelf (p o)).hRow) =
      mvExp ((Y.k : C) • ∑ o, ∑ col, VS.HK Y p (VS.lamG Y p o col 0 * VS.ind (o, 0))
        (VS.lamG Y p o col 1 * VS.ind (o, 1))) := by
    simp only [VS.toAllS_hRow]
    rw [Finset.smul_sum, VS.exp_sum]
    intro o _
    have h0 : MvPowerSeries.constantCoeff (∑ col, VS.HK Y p (VS.lamG Y p o col 0 * VS.ind (o, 0))
        (VS.lamG Y p o col 1 * VS.ind (o, 1))) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun _ _ => VS.cc_HK Y p _ _
    exact (VS.Cg.nsmul hA (VS.Cg.refl (V := V) hA h0) Y.k).1
  rw [hL, hR]
  exact hE
end Formalism.L2.FormalSeriesBounds
