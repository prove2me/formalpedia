-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.cmp_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:33:32.662645+00:00
-- url     : https://prove2.me/submissions/319343b0-c91e-4317-ba8a-80877e99ca1e

import Definitions.hex_b4.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValBr
import Definitions.hex_24.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValCr
import Theorems.hex_93.hex_51.Thm_Formalism_L2_FormalSeriesBounds_VP_comp_eq_map_at
import Theorems.hex_a0.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_mapAt
import Theorems.hex_9b.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_VP_mapAt_subst
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_e7.hex_40.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pt
import Theorems.hex_65.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_pair_substitution
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_FormalSeriesBounds_VP_eval_two_points_eq_subst
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq
import Theorems.hex_e0.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_subst
import Theorems.hex_fa.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_VP_pair_subst_coordinate
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_58.hex_16.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_sub__6279a8cf8e49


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {ε ε' : Pt C 1 dd} (hε : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)
    (hε' : ∀ i, MvPowerSeries.constantCoeff (ε' i) = 0) {a b : Fin dd → MvPowerSeries τ C}
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    MvPowerSeries.subst (P2 a b) (FB.expS C (ev (n := 2) ![comp1 ε (pt C dd 0), pt C dd 1] Y.h -
      ev (n := 2) ![pt C dd 0, comp1 ε' (pt C dd 1)] Y.h)) =
      mvExp (hAt Y (mapAt ε a) b - hAt Y a (mapAt ε' b)) := by
  rw [eval_two_points_eq_subst _ _ _ rfl, eval_two_points_eq_subst _ _ _ rfl, comp_eq_map_at, comp_eq_map_at]
  have k0 := cc_pt (C := C) (dd := dd) (0 : Fin 2)
  have k1 := cc_pt (C := C) (dd := dd) (1 : Fin 2)
  have hP := constantCoeff_pair_substitution ha hb
  have e0 : (fun i => MvPowerSeries.subst (P2 a b) (pt C dd (0 : Fin 2) i)) = a := funext fun i => pair_subst_coordinate ha hb 0 i
  have e1 : (fun i => MvPowerSeries.subst (P2 a b) (pt C dd (1 : Fin 2) i)) = b := funext fun i => pair_subst_coordinate ha hb 1 i
  have hcc : MvPowerSeries.constantCoeff (hAt Y (mapAt ε (pt C dd (0 : Fin 2))) (pt C dd (1 : Fin 2)) -
      hAt Y (pt C dd (0 : Fin 2)) (mapAt ε' (pt C dd (1 : Fin 2)))) = 0 := by
    rw [map_sub, cc_hAt Y (cc_mapAt hε k0) k1, cc_hAt Y k0 (cc_mapAt hε' k1), sub_zero]
  show MvPowerSeries.subst (P2 a b) (FB.expS C (hAt Y (mapAt ε (pt C dd (0 : Fin 2))) (pt C dd (1 : Fin 2)) -
      hAt Y (pt C dd (0 : Fin 2)) (mapAt ε' (pt C dd (1 : Fin 2))))) = _
  rw [expS_eq _ hcc, subst_exp hP hcc, subst_sub' hP, hAt_subst Y hP (cc_mapAt hε k0) k1,
    hAt_subst Y hP k0 (cc_mapAt hε' k1), e0, e1]
  congr 3
  · funext i; rw [mapAt_subst hP ε k0, e0]
  · funext i; rw [mapAt_subst hP ε' k1, e1]
end Formalism.L2.FormalSeriesBounds.VP
