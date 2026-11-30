-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.exp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:59:21.438523+00:00
-- url     : https://prove2.me/submissions/6165b11f-b401-45d0-9580-f479b9915526

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution {σ ι : Type} (s : Finset ι) {f : ι → MvPowerSeries σ C}
    (h : ∀ i ∈ s, MvPowerSeries.constantCoeff (f i) = 0) : mvExp (∑ i ∈ s, f i) = ∏ i ∈ s, mvExp (f i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty, Finset.prod_empty]
    ext m
    rw [MvPowerSeries.coeff_one]
    change ∑ k ∈ Finset.range (m.degree + 1),
      MvPowerSeries.coeff m ((0 : MvPowerSeries σ C) ^ k) / (k.factorial : C) = _
    rw [Finset.sum_range_succ']
    simp [MvPowerSeries.coeff_one]
  · intro a t ha ih h
    have ht : ∀ i ∈ t, MvPowerSeries.constantCoeff (f i) = 0 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, VP.exp_add (h a (Finset.mem_insert_self a t)), ih ht]
    rw [map_sum]
    exact Finset.sum_eq_zero ht
end Formalism.L2.FormalSeriesBounds.VS
