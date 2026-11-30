-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.dpull_of_ode
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:15:20.32809+00:00
-- url     : https://prove2.me/submissions/9bf66d04-8deb-4d33-8cee-5984fc984bdd

import Definitions.hex_c1.hex_16.Def_Formalism_LocalToGlobal_CharacterGerms_LogCoordOfDpull
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_CharacterGerms_PullbackLogCoordsEvalZero
import Theorems.hex_91.hex_64.Thm_Formalism_L2_FormalSeriesBounds_VP_expAll_eq
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_log_coords_eval_zero
import Theorems.hex_1a.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_VP_pderiv_pullN
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0d.hex_76.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pullPt
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_76.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_pderiv_subst_linS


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
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {Y : FBChart C V O dd} (p : ∀ o, PairData Y d (I o)) (hE : ExpODESt Y) : DPullSt Y p := by
  intro n b c F
  have hP : MvPowerSeries.HasSubst (fun q : Fin n × Fin dd => rowOf q.1 (expAll Y p q.2)) :=
    VP.hs (fun q => VP.cc_pullPt Y p q)
  have hR : MvPowerSeries.HasSubst
      (fun w : WVO I => (MvPowerSeries.X (b, w) : MvPowerSeries (Fin n × WVO I) C)) :=
    VP.hs (fun w => MvPowerSeries.constantCoeff_X _)
  have hpull : ∀ G : PS C n dd, pullN Y p G = MvPowerSeries.substAlgHom hP G := fun G => by
    rw [MvPowerSeries.coe_substAlgHom]; rfl
  have hrow : ∀ G : MvPowerSeries (WVO I) C, rowOf b G = MvPowerSeries.substAlgHom hR G := fun G => by
    rw [MvPowerSeries.coe_substAlgHom]; rfl
  have key : ∀ j : Fin dd, ∑ w : WVO I, c w • rowOf b (MvPowerSeries.pderiv C w (expAll Y p j)) =
      ∑ i : Fin dd, (∑ w : WVO I, c w * (p w.1).u w.2.1 w.2.2 i) •
        rowOf b (MvPowerSeries.subst (linS (VP.Mu Y p)) (MvPowerSeries.subst (exZero Y)
          (MvPowerSeries.pderiv C ((1 : Fin 2), i) (Y.B.FK C j)))) := by
    intro j
    have e1 : ∀ w, MvPowerSeries.pderiv C w (expAll Y p j) = ∑ i : Fin dd, VP.Mu Y p w i •
        MvPowerSeries.subst (linS (VP.Mu Y p)) (MvPowerSeries.subst (exZero Y)
          (MvPowerSeries.pderiv C ((1 : Fin 2), i) (Y.B.FK C j))) := by
      intro w
      rw [VP.expAll_eq, Formalism.L2.FormalSeriesBounds.pderiv_subst_linS]
      exact Finset.sum_congr rfl fun i _ => by rw [hE i j]
    simp only [e1, hrow, map_sum, map_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    rfl
  simp only [VP.pderiv_pullN]
  unfold DofN
  simp only [← MvPowerSeries.smul_eq_C_mul]
  rw [hpull, map_sum]
  simp only [map_mul, map_sum, map_smul]
  simp only [← hpull, VP.pullback_log_coords_eval_zero]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← smul_mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [key j]
end Formalism.L2.FormalSeriesBounds
