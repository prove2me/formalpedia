-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.Aterm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:58:36.108054+00:00
-- url     : https://prove2.me/submissions/20887791-a594-43dc-9903-cc0ecc4e4800

import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfBiadditiveCross
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_dc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_actAt
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_66.hex_97.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_smul
import Theorems.hex_49.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_VP_compose_one_action_eq_actAt
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_FormalSeriesBounds_VP_eval_two_points_eq_subst
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq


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
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (Y : FBChart C V O dd) (π : Orb → Fin 2 → Fin dd → PS C 1 dd)
    (hπ0 : ∀ o g i, MvPowerSeries.constantCoeff (π o g i) = 0) (s s' : Orb × Fin 2) :
    Aterm Y π s s' = mvExp ((Y.k : C) • hAt Y (π s.1 s.2) (actAt Y Y.w0 (π s'.1 s'.2))) := by
  unfold Aterm
  rw [eval_two_points_eq_subst _ _ _ rfl, compose_one_action_eq_actAt]
  exact expS_eq _ (cc_smul _ (cc_hAt Y (hπ0 _ _) (cc_actAt Y _ (hπ0 _ _))))
end Formalism.L2.FormalSeriesBounds.VP
