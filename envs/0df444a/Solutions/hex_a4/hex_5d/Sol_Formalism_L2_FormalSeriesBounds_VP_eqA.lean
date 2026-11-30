-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.eqA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:09:33.354922+00:00
-- url     : https://prove2.me/submissions/ac6b5519-a76a-431e-93b6-e4d1d3c0c40b

import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_CharacterGerms_PullbackLogCoordsEvalZero
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Theorems.hex_d2.hex_05.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_zeroPt
import Theorems.hex_b9.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_e
import Theorems.hex_a7.hex_2f.Thm_Formalism_L2_FormalSeriesBounds_VP_l_add
import Theorems.hex_d8.hex_f1.Thm_Formalism_L2_FormalSeriesBounds_VP_F_exZero
import Theorems.hex_21.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_VP_pderiv_l_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_28.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_ordGE_one_iff
import Theorems.hex_9f.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_pderiv_subst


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
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (m i : Fin dd) :
    ∑ k, MvPowerSeries.subst (exZero Y) (MvPowerSeries.pderiv C ((1 : Fin 2), i) (Y.B.G.F k)) * J Y m k =
      if m = i then 1 else 0 := by

  have hF := fun w => (ordGE_one_iff (Y.B.G.F w)).2 (Y.B.G.const w)
  have hX := fun (b : Fin 2) (w : Fin dd) =>
    (ordGE_one_iff (MvPowerSeries.X (b, w) : PS C 2 dd)).2 (MvPowerSeries.constantCoeff_X _)
  have hz : MvPowerSeries.HasSubst (exZero Y) := hs (fun q => by
    unfold exZero
    split_ifs
    · exact cc_e Y q.2
    · simp)
  have hsF : MvPowerSeries.HasSubst (fun k => Y.B.G.F k) := hs (fun k => Y.B.G.const k)
  have hsX1 : MvPowerSeries.HasSubst (fun k : Fin dd => (MvPowerSeries.X ((1 : Fin 2), k) : PS C 2 dd)) :=
    hs (fun k => MvPowerSeries.constantCoeff_X _)
  have h := congrArg (MvPowerSeries.pderiv C ((1 : Fin 2), i)) (l_add Y m)
  rw [map_add, pderiv_subst hF, pderiv_subst (hX 0), pderiv_subst (hX 1)] at h
  beta_reduce at h
  have s0 : ∑ w : Fin dd, MvPowerSeries.pderiv C ((1 : Fin 2), i) (MvPowerSeries.X ((0 : Fin 2), w) : PS C 2 dd) *
      MvPowerSeries.subst (fun k : Fin dd => (MvPowerSeries.X ((0 : Fin 2), k) : PS C 2 dd))
        (MvPowerSeries.pderiv C w (l Y m)) = 0 :=
    Finset.sum_eq_zero (fun w _ => by rw [MvPowerSeries.pderiv_X_of_ne (by simp), zero_mul])
  have s1 : ∑ w : Fin dd, MvPowerSeries.pderiv C ((1 : Fin 2), i) (MvPowerSeries.X ((1 : Fin 2), w) : PS C 2 dd) *
      MvPowerSeries.subst (fun k : Fin dd => (MvPowerSeries.X ((1 : Fin 2), k) : PS C 2 dd))
        (MvPowerSeries.pderiv C w (l Y m)) =
      MvPowerSeries.subst (fun k : Fin dd => (MvPowerSeries.X ((1 : Fin 2), k) : PS C 2 dd))
        (MvPowerSeries.pderiv C i (l Y m)) := by
    rw [Finset.sum_eq_single i (fun w _ hw => by
        rw [MvPowerSeries.pderiv_X_of_ne (by simpa using hw), zero_mul]) (by simp),
      MvPowerSeries.pderiv_X_self, one_mul]
  rw [s0, s1, zero_add] at h
  have h2 := congrArg (MvPowerSeries.subst (exZero Y)) h
  rw [← MvPowerSeries.coe_substAlgHom hz, map_sum] at h2
  simp only [map_mul, MvPowerSeries.coe_substAlgHom] at h2
  rw [MvPowerSeries.subst_comp_subst_apply hsX1 hz] at h2
  simp only [MvPowerSeries.subst_comp_subst_apply hsF hz, F_exZero, MvPowerSeries.subst_X hz] at h2
  have hz1 : (fun s : Fin dd => exZero Y ((1 : Fin 2), s)) = fun _ => 0 := funext fun s => by simp [exZero]
  rw [hz1, subst_zeroPt, pderiv_l_zero] at h2
  refine h2.trans ?_
  split_ifs <;> simp
end Formalism.L2.FormalSeriesBounds.VP
