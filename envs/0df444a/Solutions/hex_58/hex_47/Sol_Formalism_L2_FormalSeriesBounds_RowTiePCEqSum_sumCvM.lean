-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqSum.sumCvM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:17:29.134529+00:00
-- url     : https://prove2.me/submissions/9844f908-489f-4bc1-b8f7-5095d1422a50

import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Theorems.hex_e1.hex_94.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqSum_subst_zero_const
import Theorems.hex_00.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqSum_addCvM
import Theorems.hex_ab.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_FBChart_chart_log_constantCoeff
import Theorems.hex_fd.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_FBChart_raw_axis0
import Theorems.hex_0c.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_add
import Theorems.hex_7a.hex_31.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_zero
import Theorems.hex_74.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_constantCoeff_sg
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RowTiePCEqSum
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} {I : Fin 2 → Type}
  [∀ g, Fintype (I g)] (Y : FBChart C V O dd) (p : PairData Y d I)
namespace Formalism.L2.FormalSeriesBounds.RowTiePCEqSum
theorem _root_.solution {τ : Type} [Finite τ] {ι : Type} (s : Finset ι) (γ : ι → Fin dd → MvPowerSeries τ C)
    (hγ : ∀ c, IsCvM V (γ c)) :
    ∃ Γ : Fin dd → MvPowerSeries τ C, IsCvM V Γ ∧
      (∀ i, MvPowerSeries.subst Γ ((Y.raw p).lg i) = ∑ c ∈ s, MvPowerSeries.subst (γ c) ((Y.raw p).lg i)) ∧
      ∀ v : Fin dd → C, (∀ i, V.Ge 0 (v i)) →
        IntS V (MvPowerSeries.subst Γ ((Y.raw p).sg v) - ∑ c ∈ s, MvPowerSeries.subst (γ c) ((Y.raw p).sg v)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => ⟨map_zero _, intS_zero⟩, fun i => ?_, fun v _ => ?_⟩
    · rw [Finset.sum_empty]
      exact subst_zero_const _ (Y.chart_log_constantCoeff p i)
    · rw [Finset.sum_empty, sub_zero, subst_zero_const _ ((Y.raw p).constantCoeff_sg (Y.raw_axis0 p) v)]
      exact intS_zero
  | insert c s hc ih =>
    obtain ⟨Γ, hΓ, hL, hS⟩ := ih
    obtain ⟨Γ', hΓ', hL', hS'⟩ := addCvM Y p Γ (γ c) hΓ (hγ c)
    refine ⟨Γ', hΓ', fun i => ?_, fun v hv => ?_⟩
    · rw [hL', hL, Finset.sum_insert hc]
      ring
    · rw [Finset.sum_insert hc]
      have := intS_add (hS' v hv) (hS v hv)
      convert this using 1
      ring
end Formalism.L2.FormalSeriesBounds.RowTiePCEqSum
