-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.pullback_log_coords_eval_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:36:06.193322+00:00
-- url     : https://prove2.me/submissions/acb40139-732b-4dc0-9182-26b2310dcf4e

import Definitions.hex_c1.hex_16.Def_Formalism_LocalToGlobal_CharacterGerms_LogCoordOfDpull
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_CharacterGerms_PullbackLogCoordsEvalZero
import Theorems.hex_91.hex_64.Thm_Formalism_L2_FormalSeriesBounds_VP_expAll_eq
import Theorems.hex_93.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_exZero
import Theorems.hex_db.hex_e5.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_zero__0bce5ca5ae89
import Theorems.hex_f1.hex_67.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_two_points_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0d.hex_76.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pullPt
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_e4.hex_54.Thm_Formalism_L2_FormalSeriesBounds_ordGE_linS
import Theorems.hex_28.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_ordGE_one_iff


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
open Formalism.L2.FormalSeriesBounds.VP
variable (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o))
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {n : ℕ} (b : Fin n) (G : PS C 2 dd) :
    pullN Y p (ev (n := n) ![pt C dd b, 0] G) =
      rowOf b (MvPowerSeries.subst (linS (Mu Y p)) (MvPowerSeries.subst (exZero Y) G)) := by
  have hl : ∀ w, MvPowerSeries.constantCoeff (linS (Mu Y p) w) = 0 :=
    fun w => (Formalism.L2.FormalSeriesBounds.ordGE_one_iff _).1 (Formalism.L2.FormalSeriesBounds.ordGE_linS _ w)
  have h1 : MvPowerSeries.HasSubst
      (fun q : Fin 2 × Fin dd => ((![pt C dd b, 0] : Fin 2 → Pt C n dd) q.1 q.2)) :=
    Formalism.L2.FormalSeriesBounds.VP.hs (fun q => constantCoeff_two_points_zero b q)
  have h2 : MvPowerSeries.HasSubst (fun q : Fin n × Fin dd => rowOf q.1 (expAll Y p q.2)) :=
    Formalism.L2.FormalSeriesBounds.VP.hs (fun q => cc_pullPt Y p q)
  have h3 : MvPowerSeries.HasSubst (exZero Y) := Formalism.L2.FormalSeriesBounds.VP.hs (cc_exZero Y)
  have h4 : MvPowerSeries.HasSubst (linS (Mu Y p)) := Formalism.L2.FormalSeriesBounds.VP.hs hl
  have h5 : MvPowerSeries.HasSubst
      (fun w : WVO I => (MvPowerSeries.X (b, w) : MvPowerSeries (Fin n × WVO I) C)) :=
    Formalism.L2.FormalSeriesBounds.VP.hs (fun w => MvPowerSeries.constantCoeff_X _)
  have h6 : MvPowerSeries.HasSubst (fun q => MvPowerSeries.subst (linS (Mu Y p)) (exZero Y q)) :=
    Formalism.L2.FormalSeriesBounds.VP.hs (fun q => Formalism.L2.FormalSeriesBounds.constantCoeff_subst_zero hl (cc_exZero Y q))
  unfold pullN ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.ev
  conv_rhs => unfold rowOf
  rw [MvPowerSeries.subst_comp_subst_apply h1 h2, MvPowerSeries.subst_comp_subst_apply h3 h4,
    MvPowerSeries.subst_comp_subst_apply h6 h5]
  congr 1
  funext q
  rcases q with ⟨i, j⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.pt]
    rw [MvPowerSeries.subst_X h2]
    simp only [exZero, if_true]
    rw [← expAll_eq]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
    simp only [exZero, one_ne_zero, if_false]
    rw [subst_zero' (fun q => cc_pullPt Y p q), subst_zero' hl, subst_zero' (fun w => MvPowerSeries.constantCoeff_X _)]
end Formalism.L2.FormalSeriesBounds.VP
