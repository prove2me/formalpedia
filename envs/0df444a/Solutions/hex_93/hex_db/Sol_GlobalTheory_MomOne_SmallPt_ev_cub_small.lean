-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.ev_cub_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:07:28.046405+00:00
-- url     : https://prove2.me/submissions/b02c2807-8eef-41b3-85f0-5ed1c870652d

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
import Theorems.hex_7b.hex_b7.Thm_GlobalTheory_MomOne_SmallPt_ev_cub
import Theorems.hex_25.hex_24.Thm_GlobalTheory_MomOne_UW_equation
import Theorems.hex_07.hex_95.Thm_GlobalTheory_MomOne_UW_norm_x_lt
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk


section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
namespace GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
private lemma one_lt_norm_y_of_small_of_not_mem (h : M.Ok) {p : ℂ} (hp : M.Small p) (hL : p ∉ M.L.lattice) :
    1 < ‖M.ι (M.y p)‖ := by
  unfold Mdl.Small at hp
  have hx : 1 < ‖M.ι (M.x p)‖ := hp.resolve_left hL
  exact hx.trans (UW.norm_x_lt M h hL hx)
end GlobalTheory.MomOne.SmallPt
end
end

set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution (h : M.Ok) {p : ℂ} (hp : M.Small p) :
    ev (cub M.W (M.ι (M.u p))) (M.ι (M.w p)) = M.ι (M.u p) ^ 3 := by
  rw [ev_cub]
  unfold Mdl.u Mdl.w
  by_cases hL : p ∈ M.L.lattice
  · simp [hL]
  · simp only [hL, if_false]
    have hY := one_lt_norm_y_of_small_of_not_mem h hp hL
    have hy' : M.ι (M.y p) ≠ 0 := fun e => by rw [e, norm_zero] at hY; linarith
    have E := congrArg M.ι (UW.equation M h hL)
    simp only [map_add, map_mul, map_pow, RingEquiv.apply_symm_apply] at E
    simp only [map_div₀, map_neg, map_one]
    field_simp
    linear_combination (-1 : ℂ_[q]) * E
end GlobalTheory.MomOne.SmallPt
